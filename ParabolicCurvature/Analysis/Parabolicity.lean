module

public import ParabolicCurvature.Analysis.Matrix

/-! # Uniform ellipticity on compact sets of admissible jets -/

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

theorem projected_rank (x v : Ambient n) :
    tensor x (elementary v v) = rank (projection x v) := by
  rw [tensor_apply,rank]
  congr 4
  ext1 a
  simp only [ContinuousLinearMap.comp_apply,elementary,ContinuousLinearMap.smulRight_apply,
    map_smul,raise_inner,innerSL_apply_apply,projected_inner x v a]

theorem linear_rank (G : Point n → ℝ) (q : Jet n) (v : Ambient n) :
    linear G q (elementary v v) =
      ‖q.1‖^2 * fderiv ℝ G (model q) (rank (projection (unit q.1) v)) +
        ⟪unit q.1,v⟫^2 := by
  rw [linear_apply,projected_rank,elementary_apply,real_inner_comm v,sq ⟪_,_⟫]

theorem linear_pos (he : Parabolic G Ω) (hq : q ∈ domain Ω)
    (v : Directions n) : 0 < linear G q (elementary v.val v.val) := by
  rw [linear_rank]
  let x : Directions n := ⟨_,unit_mem hq.1⟩
  let w := projection x.val v.val
  change 0 < ‖q.1‖^2 * fderiv ℝ G (model q) (rank w) + ⟪x.val,v.val⟫^2
  by_cases hw : w = 0
  · have hs : ⟪x.val,v.val⟫^2 = 1 := by
      have hh := projection_norm x v.val
      rw [show projection x.val v.val = 0 from hw,norm_zero,norm_eq_of_mem_sphere] at hh
      linarith
    have hz : rank (0 : Ambient n) = 0 := by
      simp [rank]
    rw [hw,hz,map_zero,hs,mul_zero,zero_add]
    exact one_pos
  have hw' := norm_pos_iff.mpr hw
  let y : Directions n := ⟨‖w‖⁻¹ • w,by simp [norm_smul,hw'.ne']⟩
  have hy : ⟪x.val,y.val⟫ = 0 := by
    change ⟪x.val,‖w‖⁻¹ • w⟫ = 0
    rw [real_inner_smul_right,show ⟪x.val,w⟫ = 0 from
      Newton.project_normal (norm_eq_of_mem_sphere x) _,mul_zero]
  have hp : 0 < fderiv ℝ G (model q) (rank w) := by
    rw [show w = ‖w‖ • y.val from (smul_inv_smul₀ hw'.ne' w).symm,rank_smul,
      map_smul,smul_eq_mul]
    exact mul_pos (sq_pos_of_pos hw') (he _ hq.2 y hy)
  exact add_pos_of_pos_of_nonneg
    (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hq.1)) hp) (sq_nonneg _)

theorem linear_continuous (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hj : J ⊆ domain Ω) :
    ContinuousOn (fun a : Jet n × Directions n => linear G a.1 (elementary a.2.val a.2.val))
      (J ×ˢ univ) := by
  have hm : ContinuousOn model J := fun _ h => (model_smooth (hj h).1).continuousAt.continuousWithinAt
  have hh : ContinuousOn (fun q : Jet n => fderiv ℝ G (model q)) J :=
    (hg.fderiv_of_isOpen (m:=∞) ho (by simp)).continuousOn.comp hm (fun _ h => (hj h).2)
  have hx : ContinuousOn (fun q : Jet n => unit q.1) J :=
    fun q h => ((unit_smooth (hj h).1).continuousAt.comp
      (f:=Prod.fst) continuous_fst.continuousAt).continuousWithinAt
  have hx' := hx.comp (s:=J ×ˢ (univ : Set (Directions n))) continuousOn_fst (fun _ h => h.1)
  have hv : Continuous (fun q : Jet n × Directions n => q.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hp := ((projection_cd n).continuous.comp_continuousOn hx').clm_apply hv.continuousOn
  simp_rw [linear_rank]
  exact ((continuous_fst.fst.norm.pow 2).continuousOn.mul
    ((hh.comp (s:=J ×ˢ (univ : Set (Directions n))) continuousOn_fst (fun _ h => h.1)).clm_apply
      ((rank_cont n).comp_continuousOn hp))).add ((hx'.inner hv.continuousOn).pow 2)

theorem ellipticity (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω) (he : Parabolic G Ω)
    (hc : IsCompact J) (hj : J ⊆ domain Ω) :
    ∃ l L : ℝ, 0 < l ∧ l ≤ L ∧ ∀ q ∈ J, IsUniformlyParabolicMatrix l L (matrix G q) := by
  have h := linear_continuous ho hg hj
  have hJ := hc.prod (isCompact_univ (X:=Directions n))
  obtain ⟨l,hl,hlo⟩ := hJ.exists_forall_le' h (fun a ha => linear_pos he (hj ha.1) a.2)
  obtain ⟨L,hL⟩ := hJ.exists_bound_of_continuousOn h
  refine ⟨l,max l L,hl,le_max_left _ _,?_⟩
  intro q hq
  refine isUniformlyParabolicMatrix_iff.mpr ⟨hl,le_max_left _ _,symmetric ho hg (hj hq),?_⟩
  intro v
  rw [matrix_form ho hg (hj hq)]
  by_cases hv : v = 0
  · simp [hv,elementary]
  let y : Directions n := ⟨‖v‖⁻¹ • v,by simp [norm_smul,hv]⟩
  have h₀ : elementary v v = ‖v‖^2 • elementary y.val y.val := by
    have hh : ‖v‖ • y.val = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
    conv_lhs => rw [← hh]
    ext a b
    simp only [elementary_apply,real_inner_smul_left,smul_apply,smul_eq_mul]
    ring
  rw [h₀,map_smul,smul_eq_mul,mul_comm (‖v‖^2)]
  exact ⟨mul_le_mul_of_nonneg_right (hlo (q,y) ⟨hq,trivial⟩) (sq_nonneg _),
    mul_le_mul_of_nonneg_right (((Real.le_norm_self _).trans
      (hL (q,y) ⟨hq,trivial⟩)).trans (le_max_right _ _)) (sq_nonneg _)⟩

end EK

end ParabolicCurvature.Analysis
