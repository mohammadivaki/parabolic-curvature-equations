import ParabolicCurvature.QuotientIdentity
import ParabolicCurvature.QuotientCount

/-! # The estimates with exponent ℓ − k + 1 -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

def quotientConstant (n k ℓ : ℕ) (c ε : ℝ) :=
  (((n:ℝ) / ε) ^ (ℓ-(k+1))) / (((ℓ-k:ℕ):ℝ) * c)

theorem quotientConstant_pos (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n)
    (hc : 0 < c) (hε : 0 < ε) : 0 < quotientConstant n k ℓ c ε := by
  have hn : 0 < n := by omega
  have hd := Nat.sub_pos_of_lt hkl
  unfold quotientConstant
  positivity

theorem scaled_power (hk : k < ℓ) (hℓ : ℓ ≤ n) (hc : 0 < c) (hκ : κ ∈ gammaPlus n) :
    scaledQuotient k ℓ c κ ^ (((ℓ-k:ℕ):ℝ) + 1) =
      c * (sigma ℓ κ / sigma k κ) * scaledQuotient k ℓ c κ := by
  have hd : 0 < ((ℓ-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hv := mul_pos hc (div_pos (sigma_pos hℓ hκ) (sigma_pos (hk.le.trans hℓ) hκ))
  rw [Real.rpow_add (scaled_positive (hk.le.trans hℓ) hℓ hc hκ), Real.rpow_one]
  rw [scaledQuotient, ← Real.rpow_mul hv.le, inv_mul_cancel₀ hd.ne',Real.rpow_one]

theorem quotient_comparison (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hc : 0 < c)
    (hε : 0 < ε) (hκ : κ ∈ gammaEps ε) :
    scaledQuotient k ℓ c κ * (sigma (k+1) κ / sigma k κ) ≤
      ((ℓ-k:ℕ):ℝ) * (quotientConstant n k ℓ c ε *
        scaledQuotient k ℓ c κ ^ (((ℓ-k:ℕ):ℝ)+1)) := by
  have hd : 0 < ((ℓ-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkl
  have hv := scaled_positive (hkl.le.trans hℓ) hℓ hc hκ.1
  have hu := sigma_pos (hkl.le.trans hℓ) hκ.1
  have hm := sigma_iterate (show k+1 ≤ ℓ from hkl) hℓ hε hκ
  rw [scaled_power hkl hℓ hc hκ.1,quotientConstant]
  calc
    _ ≤ scaledQuotient k ℓ c κ * ((((n:ℝ) / ε) ^ (ℓ-(k+1)) * sigma ℓ κ) / sigma k κ) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hu.le) hv.le
    _ = _ := by field_simp

theorem scaled_component_bound (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n)
    (hc : 0 < c) (hε : 0 < ε) (hκ : κ ∈ gammaEps ε) (i : Fin n) :
    partialCurvature (scaledQuotient k ℓ c) κ i * κ i^2 ≤
      quotientConstant n k ℓ c ε * scaledQuotient k ℓ c κ ^ (((ℓ-k:ℕ):ℝ)+1) := by
  have hd : 0 < ((ℓ-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkl
  exact le_of_mul_le_mul_left ((weighted_partial_le hk hkl hℓ hc hκ.1 i).trans
    (quotient_comparison hkl hℓ hc hε hκ)) hd

theorem scaled_sum_bound (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n)
    (hc : 0 < c) (hε : 0 < ε) (hκ : κ ∈ gammaEps ε) :
    (∑ i, partialCurvature (scaledQuotient k ℓ c) κ i * κ i^2) ≤
      ((k:ℝ)+1) * quotientConstant n k ℓ c ε * scaledQuotient k ℓ c κ ^ (((ℓ-k:ℕ):ℝ)+1) := by
  have hd : 0 < ((ℓ-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkl
  have hv := scaled_positive (hkl.le.trans hℓ) hℓ hc hκ.1
  have ht := mul_nonneg hv.le (div_nonneg
    (mul_nonneg (by positivity : 0 ≤ (ℓ:ℝ)+1) (sigma_nonneg (ℓ+1) hκ.1))
    (sigma_pos hℓ hκ.1).le)
  apply le_of_mul_le_mul_left _ hd
  rw [sum_weighted_partial hk hkl hℓ hc hκ.1]
  have hh := mul_le_mul_of_nonneg_left (quotient_comparison hkl hℓ hc hε hκ)
    (by positivity : 0 ≤ (k:ℝ)+1)
  linear_combination hh + ht

end ParabolicCurvature
