import ParabolicCurvature.PolarProjective
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # The inverse projective radial coordinate -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Analysis.Polar.Projective

variable {m : CurvedLaw} {w d : ℝ → ℝ} {J : Set ℝ}

theorem ratio_injective (W : Projective m w d J) : InjOn (ratio w d) J := by
  have hc : ContinuousOn (ratio w d) J :=
    fun r hr => (W.smooth_ratio hr).continuousAt.continuousWithinAt
  have hσ : m.σ = 1 ∨ m.σ = -1 := by cases m <;> simp [CurvedLaw.σ]
  rcases hσ with he|he
  · refine (strictAntiOn_of_deriv_neg W.interval hc ?_).injOn
    intro r hr
    rw [(W.quotient r (interior_subset hr)).deriv,he]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (W.pos _ (interior_subset hr)).1)
  · refine (strictMonoOn_of_deriv_pos W.interval hc ?_).injOn
    intro r hr
    rw [(W.quotient r (interior_subset hr)).deriv,he,neg_neg]
    exact div_pos one_pos (sq_pos_of_pos (W.pos _ (interior_subset hr)).1)

theorem ratio_regular (W : Projective m w d J) {r : ℝ} (hr : r ∈ J) :
    ∃ L : ℝ ≃L[ℝ] ℝ, HasFDerivAt (ratio w d) (L : ℝ →L[ℝ] ℝ) r := by
  have hσ : m.σ ≠ 0 := by cases m <;> norm_num [CurvedLaw.σ]
  have hn := div_ne_zero (neg_ne_zero.mpr hσ) (pow_ne_zero 2 (W.pos _ hr).1.ne')
  have hd := (W.smooth_ratio hr).hasStrictDerivAt (W.quotient r hr) (by simp)
  exact ⟨_,(hd.hasStrictFDerivAt_equiv hn).hasFDerivAt⟩

theorem image_open (W : Projective m w d J) : IsOpen (ratio w d '' J) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨r,hr,rfl⟩
  obtain ⟨L,hL⟩ := W.ratio_regular hr
  rw [← ((W.smooth_ratio hr).hasStrictFDerivAt hL (by simp)).map_nhds_eq_of_equiv]
  exact image_mem_map (W.isOpen.mem_nhds hr)

theorem inverse (W : Projective m w d J) :
    ∃ χ : ℝ → ℝ, ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r) := by
  have he := W.ratio_injective.leftInvOn_invFunOn
  refine ⟨Function.invFunOn (ratio w d) J,fun r hr => ⟨he hr,?_⟩⟩
  obtain ⟨L,hL⟩ := W.ratio_regular hr
  have hc := W.smooth_ratio hr
  have hi := hc.hasStrictFDerivAt hL (by simp)
  refine (hc.to_localInverse hL (by simp)).congr_of_eventuallyEq (hi.localInverse_unique ?_)
  filter_upwards [W.isOpen.mem_nhds hr] with t ht using he ht

end ParabolicCurvature.Analysis.Polar.Projective
