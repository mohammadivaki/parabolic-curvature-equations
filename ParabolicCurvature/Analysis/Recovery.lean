module

public import ParabolicCurvature.Analysis.Annulus

/-! # The angular jet and the second derivatives on a ray -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti.PDE
open scoped Matrix.Norms.Elementwise

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open LabelFlow Continuation

variable {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {u v : ℝ → Ambient n → ℝ} {I J : Set ℝ} {R : ℝ}

open Radial.SmoothSymbol (sym sym_hessian sym_apply raw_apply)

namespace EK

variable {q : Jet n} {x : Ambient n} {f : Ambient n → ℝ} {K : Set (Point n)}
    {A B : Mat n} {r a b : ℝ} {J : Set (Jet n)}

theorem rays (F : Flow G Ω I u) {t : ℝ} (ht : t ∈ I) : Radial.OnRays (u t) := by
  refine ⟨fun x hx => (F.spatial t ht).contDiffAt ((offZero_open n).mem_nhds hx),?_⟩
  intro x r hr
  by_cases hx : x = 0
  · rw [hx,smul_zero]
  have h : directionOf (r • x) = directionOf x := by
    conv_lhs => rw [← norm_smul_directionOf x,smul_smul]
    exact directionOf_pos_smul (mul_pos hr (norm_pos_iff.mpr hx)) _
  rw [F.radial t ht (r • x),h,← F.radial t ht x]

def jetAt (t : ℝ) (f : Ambient n → ℝ) (x : Ambient n) : Jet n :=
  (x,t,f x,gradient f x,hessianMatrix f x)

theorem ray_val (h : Radial.OnRays f) (hx : x ≠ 0) : f x = f (directionOf x).val := by
  have he := h.scale (directionOf x).val _ (norm_pos_iff.mpr hx)
  rwa [norm_smul_directionOf] at he

theorem ray_grad (h : Radial.OnRays f) (hx : x ≠ 0) :
    gradient f x = ‖x‖⁻¹ • slope f (directionOf x).val := by
  have hn := offZero_dir (directionOf x)
  have he := h.first hn (norm_pos_iff.mpr hx)
  rw [norm_smul_directionOf] at he
  rw [slope,projection_apply,Newton.project,raiseL_apply,Newton.raise_inner,h.radial hn,
    zero_smul,sub_zero]
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,he,real_inner_smul_left,real_inner_comm,Newton.raise_inner]
  rfl

theorem ray_hess (h : Radial.OnRays f) (hx : x ≠ 0) (v w : Ambient n) :
    fderiv ℝ (fderiv ℝ f) x v w =
      ‖x‖⁻¹ ^ 2 * fderiv ℝ (fderiv ℝ f) (directionOf x).val v w := by
  have he := h.second (offZero_dir (directionOf x)) (norm_pos_iff.mpr hx) v w
  rwa [norm_smul_directionOf] at he

theorem ray_sym (h : Radial.OnRays f) (hx : x ≠ 0) :
    ‖x‖^2 • sym n (hessianMatrix f x) = fderiv ℝ (fderiv ℝ f) (directionOf x).val := by
  ext v w
  rw [smul_apply,smul_apply,smul_eq_mul,sym_hessian (h.smooth x hx),ray_hess h hx,inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]

theorem ray_model (h : Radial.OnRays f) (hx : x ≠ 0) (t : ℝ) :
    model (jetAt t f x) = data f (directionOf x).val := by
  have he : unit x = (directionOf x).val := by simp [directionOf,hx]
  simp only [model,jetAt,radii,data,state,he,ray_sym h hx,ray_val h hx,ray_grad h hx,
    smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  congr 3
  change shape _ _ = shape _ _
  rw [shape,shape,jet]
  simp only [h.radial (offZero_dir (directionOf x))]
  rfl

theorem ray_eval (h : Radial.OnRays f) (hx : x ≠ 0) (G : Point n → ℝ) (t : ℝ) :
    eval G (jetAt t f x) = G (data f (directionOf x).val) := by
  have he : unit x = (directionOf x).val := by simp [directionOf,hx]
  have hn := offZero_dir (directionOf x)
  change G (model (jetAt t f x)) + sym n (hessianMatrix f x) (unit x) (unit x) = _
  rw [ray_model h hx,sym_hessian (h.smooth x hx),ray_hess h hx,he,h.mixed hn,h.radial hn,
    neg_zero,mul_zero,add_zero]

def recover (q : Point n) (a b : Ambient n) : ℝ :=
  ⟪b,q.1.2.2 a⟫ - q.1.2.1 * (⟪a,b⟫ - ⟪q.1.1,a⟫ * ⟪q.1.1,b⟫) -
    ⟪q.1.1,a⟫ * ⟪q.2,b⟫ - ⟪q.1.1,b⟫ * ⟪q.2,a⟫

theorem hessian_of_data (h : Radial.OnRays f) (y : Directions n) (a b : Ambient n) :
    fderiv ℝ (fderiv ℝ f) y.val a b = recover (data f y.val) a b := by
  have hn := offZero_dir y
  have he : ⟪y.val,y.val⟫ = 1 := by rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
  have hs (v : Ambient n) : ⟪slope f y.val,v⟫ = fderiv ℝ f y.val v := by
    rw [slope,projection_apply,Newton.project,raiseL_apply,Newton.raise_inner,h.radial hn,
      zero_smul,sub_zero,real_inner_comm,Newton.raise_inner]
  simp only [recover,data,state,hs]
  rw [shape,ContinuousLinearMap.comp_apply,projected_inner,ContinuousLinearMap.comp_apply,
    add_apply,inner_add_right,ContinuousLinearMap.comp_apply,raiseL_apply,
    Newton.raise_inner,smul_apply,ContinuousLinearMap.id_apply,real_inner_smul_right]
  simp only [jet,projection_apply,Newton.project,map_sub,map_smul,sub_apply,smul_apply,
    smul_eq_mul,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    (h.smooth _ hn).isSymmSndFDerivAt (by simp) y.val b,h.mixed hn,h.radial hn,he,
    real_inner_comm b y.val,real_inner_comm b a]
  ring

end EK

end ParabolicCurvature.Analysis
