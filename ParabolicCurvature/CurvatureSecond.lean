import ParabolicCurvature.QuotientDerivative
import ParabolicCurvature.EvolutionCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Second derivative test for a reciprocal function -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

namespace Evolution

private theorem second_test {g d : ℝ → ℝ} {a : ℝ} (hm : IsLocalMax g 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (d t) t)
    (hdd : HasDerivAt d a 0) : a ≤ 0 := by
  by_contra! h
  have hd₀ := hm.hasDerivAt_eq_zero hd.self_of_nhds
  have hg : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt g (d t) t ∧ 0 < d t ∧ g t ≤ g 0 := by
    have hm' : ∀ᶠ t in 𝓝 (0:ℝ), g t ≤ g 0 := hm
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hdd.tendsto_slope_zero_right.eventually_const_lt h,
      hm'.filter_mono nhdsWithin_le_nhds] with t ht ht' hdt hm₁
    simp only [zero_add, hd₀, sub_zero, smul_eq_mul] at hdt
    exact ⟨ht,pos_of_mul_pos_right hdt (inv_nonneg.mpr (le_of_lt ht')),hm₁⟩
  obtain ⟨r, hr, hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hg
  have hcont : ContinuousOn g (Icc 0 r) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hlt
    · subst t
      exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hI ⟨hlt, ht.2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope g d hr hcont
    (fun _ ht => (hI (Ioo_subset_Ioc_self ht)).1)
  have hc := (hI (Ioo_subset_Ioc_self hx)).2.1
  rw [he] at hc
  exact hc.not_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hI ⟨hr,le_rfl⟩).2.2) (sub_nonneg.mpr hr.le))

theorem midpoint_second {g d : ℝ → ℝ} {a : ℝ}
    (hm : ∀ᶠ t : ℝ in 𝓝 0, g t + g (-t) ≤ 2 * g 0)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt g (d t) t)
    (hdd : HasDerivAt d a 0) : a ≤ 0 := by
  have he : IsLocalMax (fun t ↦ g t + g (-t)) 0 := by
    filter_upwards [hm] with t ht
    simpa [two_mul] using ht
  have ht : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by simpa using
    (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  have hv : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun r ↦ g r + g (-r)) (d t - d (-t)) t := by
    filter_upwards [hd,ht.eventually hd] with t h₁ h₂
    simpa [Function.comp_def,sub_eq_add_neg] using!
      h₁.add (h₂.comp t (hasDerivAt_id' t).neg)
  have hh : HasDerivAt (fun t ↦ d t - d (-t)) (a+a) 0 := by
    have hd' : HasDerivAt d a (-(0:ℝ)) := by simpa using hdd
    simpa [Function.comp_def] using! hdd.sub (hd'.comp _ (hasDerivAt_id' (0:ℝ)).neg)
  linarith [second_test he hv hh]

theorem reciprocal_midpoint {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0) (hp : 0 < g 0)
    (hm : ∀ᶠ t : ℝ in 𝓝 0, (g t)⁻¹ + (g (-t))⁻¹ ≤ 2 * (g 0)⁻¹) :
    2 / g 0 * (D (1:ℝ) g 0)^2 ≤ D (1:ℝ) (D (1:ℝ) g) 0 := by
  have hd : ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun t ↦ (g t)⁻¹) (-D (1:ℝ) g t / g t ^ 2) t := by
    filter_upwards [nearby hg,hg.continuousAt.eventually_ne hp.ne'] with t ht ht'
    exact ht.hasDerivAt.fun_inv ht'
  have he := ((diff (regD hg (1:ℝ))).hasDerivAt.neg).fun_div
    ((diff hg).hasDerivAt.pow 2) (pow_pos hp 2).ne'
  have hh := midpoint_second hm hd he
  change 2 / g 0 * (deriv g 0)^2 ≤ deriv (D (1:ℝ) g) 0
  simp only [Pi.neg_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one] at hh
  change (-deriv (D (1:ℝ) g) 0 * g 0 ^ 2 - -deriv g 0 * (2 * g 0 * deriv g 0)) /
    (g 0 ^ 2) ^ 2 ≤ 0 at hh
  field_simp at hh ⊢
  linarith

end Evolution

end ParabolicCurvature
