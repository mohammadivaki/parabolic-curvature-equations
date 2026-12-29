import ParabolicCurvature.PolarOperator

/-! # Parabolicity of the radial flow -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}

variable {m : CurvedLaw} {w d : ℝ → ℝ} {J : Set ℝ} {f : Point n → ℝ}
open LabelFlow Continuation Space

theorem shape_line (m : CurvedLaw) (w d : ℝ → ℝ) (z : Point n) (y : Ambient n) (t : ℝ) :
    let v := tilt m w z
    let l := factor m.σ (w z.1.2.1) v (tangential z) y
    shape m w d (z + t • increment y y) =
      shape m w d z + ((-m.σ / v) * t) • increment l l := by
  dsimp only
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · simp [shape,shapeJet,increment]
  · simp [shape,shapeJet,increment]
  · have ht : tangential (z + t • increment y y) = tangential z := by simp [tangential,increment]
    have hv : tilt m w (z + t • increment y y) = tilt m w z := by
      simp only [tilt,den,ht]
      simp [increment]
    simp only [shape,shapeJet,ht,hv]
    simp only [increment,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_zero,add_zero]
    ext k : 1
    simp only [shapeMap,ContinuousLinearMap.comp_apply,secondMap_apply,smul_apply,add_apply,
      ContinuousLinearMap.smulRight_apply,innerSL_apply_apply, map_smul,map_add,map_sub,
      factor_symm,div_eq_mul_inv]
    module
  · simp [shape,shapeJet,increment]

def radialSpeed (F : (Fin n → ℝ) → ℝ) (m : CurvedLaw) (w d : ℝ → ℝ) (f : Point n → ℝ)
    (z : Point n) := m.σ * (tilt m w z * m.law.speed (evalShape F (shape m w d z)) (f z))

theorem radial_smooth (h : Assumption31i F) (W : Warping w d J) (H : RadialSource m w J f)
    (hz : z ∈ admissible m w d J n) : ContDiffAt ℝ ∞ (radialSpeed F m w d f) z := by
  have hv := tilt_smooth W hz.1
  have hc := (evalShape_regular h hz.2).1.comp z (shape_smooth W hz.1)
  have hc' : 0 < evalShape F (shape m w d z) := h.positive _ (eigen_frame hz.2).1
  have hf := H.smooth z hz.1
  have hf' := H.pos z hz.1
  refine contDiffAt_const.mul (hv.mul ?_)
  cases m.law
  · exact (hc.inv hc'.ne').sub (hf.inv hf'.ne')
  · exact hf.sub hc

theorem scalar_positive {v c : ℝ} {a : ℝ → ℝ} (hv : 0 < v) (hc : 0 < c)
    (ha : 0 < a 0) (hd : HasDerivAt a (c * (-m.σ/v)) 0) (b : ℝ) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt (fun t => m.σ * (v * m.law.speed (a t) b)) k 0 := by
  cases m with
  | riemannian =>
    refine ⟨_,?_,((((hd.inv ha.ne').sub_const b⁻¹).const_mul v).const_mul 1)⟩
    simp only [CurvedLaw.σ]
    ring_nf
    positivity
  | deSitter =>
    refine ⟨_,?_,((((hd.inv ha.ne').sub_const b⁻¹).const_mul v).const_mul (-1))⟩
    simp only [CurvedLaw.σ]
    ring_nf
    positivity
  | deSitterPower =>
    refine ⟨_,?_,(((hd.const_sub b).const_mul v).const_mul (-1))⟩
    simp only [CurvedLaw.σ]
    ring_nf
    positivity

theorem radial_parabolic (h : Assumption31i F) (W : Warping w d J) (H : RadialSource m w J f) :
    Parabolic (radialSpeed F m w d f) (admissible m w d J n) := by
  intro z hz y hy
  let v := tilt m w z
  let L := factor m.σ (w z.1.2.1) v (tangential z)
  have hv := tilt_pos W hz.1
  have hw := (W.pos _ hz.1.2.1).1
  have hL : Function.Injective L := factor_injective hw hv (tilt_sq W hz.1)
  have hn : L y.val ≠ 0 := by
    intro he
    have := hL (he.trans (map_zero L).symm)
    exact (norm_ne_zero_iff.mp (by rw [show ‖y.val‖ = 1 from mem_sphere_zero_iff_norm.mp y.property]; exact one_ne_zero)) this
  have ht : ⟪(shape m w d z).1.1,L y.val⟫ = 0 := by
    change ⟪z.1.1,L y.val⟫ = 0
    simp [L,factor_apply,real_inner_smul_right,inner_sub_right,tangential_orthogonal,hy]
  obtain ⟨hs,hp⟩ := evalShape_regular h hz.2
  have ha := derivative_increment (hs.differentiableAt (by simp)) (increment (L y.val) (L y.val))
  have hd := ha.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul (-m.σ / v)) (by simp)
  have hc : 0 < evalShape F (shape m w d z) := h.positive _ (eigen_frame hz.2).1
  rw [mul_one] at hd
  obtain ⟨k,hk,hk'⟩ := scalar_positive (m:=m) hv (hp _ hn ht)
    (by simpa [Function.comp_def,zero_smul ℝ (increment (L y.val) (L y.val))] using hc) hd (f z)
  have eg : (fun t : ℝ => radialSpeed F m w d f (z + t • increment y.val y.val)) =
      (fun t : ℝ => m.σ * (v * m.law.speed (evalShape F (shape m w d z +
        ((-m.σ / v) * t) • increment (L y.val) (L y.val))) (f z))) := by
    funext t
    have hv' : tilt m w (z + t • increment y.val y.val) = v := by
      simp [v,tilt,den,tangential,increment]
    have hf' : f (z + t • increment y.val y.val) = f z := by
      rcases z with ⟨⟨x,r,A⟩,p⟩
      simp only [increment,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]
      exact H.constant _ _ _ _ _
    rw [radialSpeed,shape_line,hv',hf']
  have hg := derivative_increment ((radial_smooth h W H hz).differentiableAt (by simp))
    (increment y.val y.val)
  rw [eg] at hg
  exact (hg.unique hk').symm ▸ hk

def radial (h : Assumption31i F) (W : Warping w d J) (H : RadialSource m w J f) :
    RadialEquation F m where
  Ω := admissible m w d J n
  v := tilt m w
  κ := fun y => eigen (shape m w d y)
  f := f
  G := radialSpeed F m w d f
  domain := admissible_open W
  smooth := fun _ hz => (radial_smooth h W H hz).contDiffWithinAt
  elliptic := radial_parabolic h W H
  tilt := fun _ hz => tilt_pos W hz.1
  continuous := fun _ hz => (tilt_smooth W hz.1).continuousAt.continuousWithinAt
  convex := fun _ hz => (eigen_frame hz.2).1
  equation := fun _ _ => rfl

theorem radial_continuous (h : Assumption31i F) (W : Warping w d J) (H : RadialSource m w J f) :
    ContinuousOn (radial h W H).κ (radial h W H).Ω :=
  eigen_continuous.comp (fun _ hz => (shape_smooth W hz.1).continuousAt.continuousWithinAt)
    (fun _ hz => hz.2)

end ParabolicCurvature.Analysis.Polar
