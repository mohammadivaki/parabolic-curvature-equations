module

public import ParabolicCurvature.Analysis.Jets

/-! # Absorbing the drift and the zeroth order coefficient

We use the radial averages in Short.projected_jet and the small-time
interpolation in Short.lower_small for both lower derivatives.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite


open TauCeti.ParabolicC2HolderSpace

attribute [local semireducible] TauCeti.ParabolicC2HolderSpace

theorem small_lower (n : ℕ) (hα : 0 < α) (hα₁ : α < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {T} {hT : 0 < T}, T ≤ τ →
      ∃ V : Classical n α hT →L[ℝ] Field n α T (Lower n),
        (∀ u, ZeroInitial u → ‖V u‖ ≤ ε * ‖u‖) ∧
        ∀ u (x : Directions n) t, V u (slabMk x t) =
          lower (solution u t.val) x.val := by
  have hw : ContDiff ℝ 1 weight := by unfold weight; fun_prop
  have hr : ContDiff ℝ 1 (fun t => weight t * t) := hw.mul contDiff_id
  obtain ⟨A,hA,hU⟩ := mean_operator ℝ n hα weight weight_cont
  obtain ⟨B,hB,hV⟩ := mean_operator (Dual n) n hα _ hr.continuous
  obtain ⟨τ,hτ,hs⟩ := lower_small n hα₁ (show 0 < ε/(A+B) by positivity)
  refine ⟨τ,hτ,?_⟩
  intro T hT ht
  obtain ⟨U,hu,h₀⟩ := hU T
  obtain ⟨V,hv,h₁⟩ := hV T
  let J : Classical n α hT →L[ℝ] Field n α T (Lower n) :=
    HolderSpace.prodMkL.comp ((U.comp (valueHolderL hα₁.le)).prod
      (V.comp (spatialFDerivHolderL hα₁.le)))
  refine ⟨J,?_,?_⟩
  · intro u h
    have hu' := (U.le_of_opNorm_le hu (valueHolderL hα₁.le u)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (norm_nonneg _))
    have hv' := (V.le_of_opNorm_le hv (spatialFDerivHolderL hα₁.le u)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (norm_nonneg _))
    refine (pair_bound _ _).trans ((add_le_add hu' hv').trans ?_)
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left (hs ht u h) (by positivity)).trans_eq ?_
    field_simp
  · intro u x t
    have hs : ContDiff ℝ 2 (slice u t) := u.contDiff_spatialSlice t
    rw [solution_slice,lower,average_fderiv hw (hs.of_le (by decide))]
    have h₁' (y) : fderiv ℝ (slice u t) y = spatialFDerivL u (slabMk y t) := u.fderiv_eq _ _
    simp only [J,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      HolderSpace.prodMkL_apply,h₀,h₁,mean,ray,space_slabMk,slabTime_slabMk,
      valueHolderL_apply,spatialFDerivHolderL_apply,Short.average,slice,h₁']

theorem correct_lower (n : ℕ) (hα : 0 < α) (hα₁ : α < 1) {K : ℝ}
    (hK : 0 < K) (hM : 0 ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {T} {hT : 0 < T}, T ≤ τ → ∀ S : Source n α hT,
      ‖S‖ ≤ K → (∀ f, ZeroInitial (S f)) → ∀ v : Field n α T (Coeff n), ‖v‖ ≤ M →
      ∃ L : Round n α T →L[ℝ] Round n α T, ‖L‖ ≤ 2 ∧
        ∀ f (x : Directions n) t, L f (slabMk x t) =
          v (slabMk x t) (lower (solution (S (L f)) t) x.val) + f (slabMk x t) := by
  have hpos : 0 < 1 / 2 / (M+1) / K := by positivity
  obtain ⟨τ,hτ,hs⟩ := small_lower n hα hα₁ hpos
  refine ⟨τ,hτ,?_⟩
  intro T hT ht S hS h₀ v hv
  obtain ⟨J,hj,he⟩ := hs (hT:=hT) ht
  let Q : Field n α T (Lower n) →L[ℝ] Round n α T :=
    (ContinuousLinearMap.id ℝ (Coeff n)).compHolder₂ v
  have hQ : ‖Q‖ ≤ M+1 := Q.opNorm_le_bound (by positivity) (fun f =>
    (ContinuousLinearMap.norm_id_compHolder₂_apply_le v f).trans
      (mul_le_mul_of_nonneg_right (hv.trans (le_add_of_nonneg_right zero_le_one))
        (norm_nonneg _)))
  let R := Q.comp (J.comp S)
  have hR : ‖R‖ ≤ 1 / 2 := by
    refine R.opNorm_le_bound (by norm_num) (fun f => ?_)
    calc
      _ ≤ (M+1) * ‖J (S f)‖ := Q.le_of_opNorm_le hQ _
      _ ≤ (M+1) * (1 / 2 / (M+1) / K * (K * ‖f‖)) :=
        mul_le_mul_of_nonneg_left ((hj _ (h₀ f)).trans
          (mul_le_mul_of_nonneg_left (S.le_of_opNorm_le hS f) hpos.le)) (by positivity)
      _ = _ := by field_simp
  obtain ⟨L,hl,hL⟩ := invert_error (-R) (by rwa [norm_neg])
  refine ⟨L,hl,fun f x t => ?_⟩
  have h := congrArg (fun g : Round n α T => g (slabMk x t)) (hL f)
  change L f (slabMk x t) + -(R (L f) (slabMk x t)) = f (slabMk x t) at h
  have heq : R (L f) (slabMk x t) =
      v (slabMk x t) (lower (solution (S (L f)) t) x.val) := by
    simp only [R,Q,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.id_apply,he]
  rw [← heq,← h]
  abel

end ParabolicCurvature.Analysis
