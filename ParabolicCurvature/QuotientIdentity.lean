import ParabolicCurvature.QuotientDerivative

/-! # The contraction of the coordinate derivatives with κᵢ² -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

theorem scaled_positive (hk : k ≤ n) (hℓ : ℓ ≤ n) (hc : 0 < c)
    (hκ : κ ∈ gammaPlus n) : 0 < scaledQuotient k ℓ c κ :=
  Real.rpow_pos_of_pos (mul_pos hc (div_pos (sigma_pos hℓ hκ) (sigma_pos hk hκ))) _

theorem weighted_log_sigma (hp : 1 ≤ p) (hpn : p ≤ n)
    (hκ : κ ∈ gammaPlus n) (i : Fin n) :
    (sigmaOmit (p-1) κ i / sigma p κ) * κ i ^ 2 =
      κ i - κ i * sigmaOmit p κ i / sigma p κ := by
  have hh := sigma_succ (p-1) κ i
  rw [Nat.sub_add_cancel hp] at hh
  have hs := sigma_pos hpn hκ
  field_simp
  linear_combination -κ i * hh

theorem weighted_partial (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hc : 0 < c)
    (hκ : κ ∈ gammaPlus n) (i : Fin n) :
    ((ℓ-k:ℕ):ℝ) * (partialCurvature (scaledQuotient k ℓ c) κ i * κ i ^ 2) =
      scaledQuotient k ℓ c κ *
        (κ i * sigmaOmit k κ i / sigma k κ - κ i * sigmaOmit ℓ κ i / sigma ℓ κ) := by
  rw [← mul_assoc,scaled_partial hk hkl hℓ hc hκ,mul_assoc,sub_mul,
    weighted_log_sigma (hk.trans hkl.le) hℓ hκ,weighted_log_sigma hk (hkl.le.trans hℓ) hκ]
  ring

/-- The repeated index i in the proof of Lemma 3.14 is summed. -/
theorem sum_weighted_partial (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hc : 0 < c)
    (hκ : κ ∈ gammaPlus n) :
    ((ℓ-k:ℕ):ℝ) * (∑ i, partialCurvature (scaledQuotient k ℓ c) κ i * κ i ^ 2) =
      scaledQuotient k ℓ c κ *
        (((k:ℝ)+1) * sigma (k+1) κ / sigma k κ -
          ((ℓ:ℝ)+1) * sigma (ℓ+1) κ / sigma ℓ κ) := by
  rw [Finset.mul_sum]
  simp only [weighted_partial hk hkl hℓ hc hκ,← Finset.mul_sum,
    Finset.sum_sub_distrib,div_eq_mul_inv,← Finset.sum_mul,sum_weighted_omit]

/-- Retaining one omission term gives the estimate for each i separately. -/
theorem weighted_partial_le (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hc : 0 < c)
    (hκ : κ ∈ gammaPlus n) (i : Fin n) :
    ((ℓ-k:ℕ):ℝ) * (partialCurvature (scaledQuotient k ℓ c) κ i * κ i ^ 2) ≤
      scaledQuotient k ℓ c κ * (sigma (k+1) κ / sigma k κ) := by
  rw [weighted_partial hk hkl hℓ hc hκ]
  apply mul_le_mul_of_nonneg_left _ (scaled_positive (hkl.le.trans hℓ) hℓ hc hκ).le
  apply (sub_le_self _ (div_nonneg (mul_nonneg (hκ i).le
    (sigmaOmit_nonneg ℓ hκ i)) (sigma_pos hℓ hκ).le)).trans
  apply div_le_div_of_nonneg_right _ (sigma_pos (hkl.le.trans hℓ) hκ).le
  rw [sigma_succ k κ i]
  exact le_add_of_nonneg_left (sigmaOmit_nonneg (k+1) hκ i)

end ParabolicCurvature
