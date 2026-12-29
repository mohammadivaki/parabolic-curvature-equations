import ParabolicCurvature.QuotientBounds

/-! # Lemma 3.14 of Bryan–Ivaki–Scheuer

The paper uses unnormalized elementary symmetric polynomials. Both
normalizations have the same growth exponent on each truncated cone.
-/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

/-- The first equality in the proof, with an explicit differentiation index. -/
theorem quotient_partial (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n)
    (hκ : κ ∈ gammaPlus n) (i : Fin n) :
    ((ℓ-k:ℕ):ℝ) * partialCurvature (quotient k ℓ) κ i =
      quotient k ℓ κ * (partialCurvature (sigma ℓ) κ i / sigma ℓ κ -
        partialCurvature (sigma k) κ i / sigma k κ) := by
  rw [quotient_scaled,sigma_partial (hk.trans hkl.le),sigma_partial hk]
  exact scaled_partial hk hkl hℓ one_pos hκ i

theorem normalizedQuotient_partial (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n)
    (hκ : κ ∈ gammaPlus n) (i : Fin n) :
    ((ℓ-k:ℕ):ℝ) * partialCurvature (normalizedQuotient k ℓ) κ i =
      normalizedQuotient k ℓ κ * (partialCurvature (sigma ℓ) κ i / sigma ℓ κ -
        partialCurvature (sigma k) κ i / sigma k κ) := by
  rw [normalizedQuotient_scaled,sigma_partial (hk.trans hkl.le),sigma_partial hk]
  exact scaled_partial hk hkl hℓ (div_pos
    (by exact_mod_cast Nat.choose_pos (hkl.le.trans hℓ)) (by exact_mod_cast Nat.choose_pos hℓ)) hκ i

/-- The second equality, including the endpoint ℓ = n where σₙ₊₁ vanishes. -/
theorem quotient_sum_identity (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n)
    (hκ : κ ∈ gammaPlus n) :
    ((ℓ-k:ℕ):ℝ) * (∑ i, partialCurvature (quotient k ℓ) κ i * κ i ^ 2) =
      quotient k ℓ κ *
        (((k:ℝ)+1) * sigma (k+1) κ / sigma k κ -
          ((ℓ:ℝ)+1) * sigma (ℓ+1) κ / sigma ℓ κ) := by
  rw [quotient_scaled]
  exact sum_weighted_partial hk hkl hℓ one_pos hκ

theorem scaled_lambda (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hc : 0 < c) :
    LambdaExponent (scaledQuotient (n:=n) k ℓ c) (((ℓ-k:ℕ):ℝ)+1) := by
  intro ε hε
  exact ⟨_,quotientConstant_pos hk hkl hℓ hc hε,fun _ hκ ↦
    scaled_component_bound hk hkl hℓ hc hε hκ⟩

/-- Lemma 3.14, with the exponent from the proof. -/
theorem lemma_3_14 (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    LambdaExponent (quotient (n:=n) k ℓ) (((ℓ-k:ℕ):ℝ)+1) := by
  rw [quotient_scaled]
  exact scaled_lambda hk hkl hℓ one_pos

theorem quotient_mem_lambda (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    Lambda (quotient (n:=n) k ℓ) :=
  ⟨_,lemma_3_14 hk hkl hℓ⟩

/-- The contraction appearing in the proof of Lemma 3.14. -/
theorem lemma_3_14_contraction (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n)
    (hε : 0 < ε) (hκ : κ ∈ gammaEps ε) :
    (∑ i, partialCurvature (quotient k ℓ) κ i * κ i ^ 2) ≤
      ((k:ℝ)+1) * quotientConstant n k ℓ 1 ε * quotient k ℓ κ ^ (((ℓ-k:ℕ):ℝ)+1) := by
  rw [quotient_scaled]
  exact scaled_sum_bound hk hkl hℓ one_pos hε hκ

/-- The same assertion with σⱼ divided by the binomial coefficient. -/
theorem lemma_3_14_normalized (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    LambdaExponent (normalizedQuotient (n:=n) k ℓ) (((ℓ-k:ℕ):ℝ)+1) := by
  rw [normalizedQuotient_scaled]
  exact scaled_lambda hk hkl hℓ (div_pos
    (by exact_mod_cast Nat.choose_pos (hkl.le.trans hℓ)) (by exact_mod_cast Nat.choose_pos hℓ))

theorem normalizedQuotient_mem_lambda (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    Lambda (normalizedQuotient (n:=n) k ℓ) :=
  ⟨_,lemma_3_14_normalized hk hkl hℓ⟩

end ParabolicCurvature
