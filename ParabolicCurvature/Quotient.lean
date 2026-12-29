import ParabolicCurvature.DirectConcavity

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

/-- Strict monotonicity of the normalized quotient gives the sign of
each summand independently of the normalization. -/
theorem scaled_partial_pos (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hc : 0 < c)
    (hκ : κ ∈ gammaPlus n) (i : Fin n) :
    0 < partialCurvature (scaledQuotient k ℓ c) κ i := by
  have hd : 0 < ((ℓ-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkl
  have hp := normalizedRatio_partial_pos hkl hℓ hκ i
  have hs : 0 < partialCurvature (scaledQuotient k ℓ (ratioScale n k ℓ)) κ i := by
    rw [partialCurvature,← (normalizedRatio_near hkl hℓ hκ).fderiv_eq]
    exact hp
  have hr := ratioScale_pos hkl hℓ
  have he := mul_pos hd hs
  rw [scaled_partial hk hkl hℓ hr hκ i] at he
  have hv := pos_of_mul_pos_right he (scaled_positive (hkl.le.trans hℓ) hℓ hr hκ).le
  apply pos_of_mul_pos_right _ hd.le
  rw [scaled_partial hk hkl hℓ hc hκ i]
  exact mul_pos (scaled_positive (hkl.le.trans hℓ) hℓ hc hκ) hv

theorem scaled_term_nonneg (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hc : 0 < c)
    (hκ : κ ∈ gammaPlus n) (i : Fin n) :
    0 ≤ partialCurvature (scaledQuotient k ℓ c) κ i * κ i ^ 2 :=
  mul_nonneg (scaled_partial_pos hk hkl hℓ hc hκ i).le (sq_nonneg _)

theorem scaled_lambda (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) (hc : 0 < c) :
    LambdaExponent (scaledQuotient (n:=n) k ℓ c) (((ℓ-k:ℕ):ℝ)+1) := by
  intro ε hε
  refine ⟨((k:ℝ)+1) * quotientConstant n k ℓ c ε,
    mul_pos (by positivity) (quotientConstant_pos hk hkl hℓ hc hε),fun κ hκ i ↦ ?_⟩
  exact (Finset.single_le_sum (fun j _ ↦ scaled_term_nonneg hk hkl hℓ hc hκ.1 j)
    (Finset.mem_univ i)).trans (scaled_sum_bound hk hkl hℓ hc hε hκ)

/-- The contraction appearing in the proof of Lemma 3.14. -/
theorem lemma_3_14_contraction (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n)
    (hε : 0 < ε) (hκ : κ ∈ gammaEps ε) :
    (∑ i, partialCurvature (quotient k ℓ) κ i * κ i ^ 2) ≤
      ((k:ℝ)+1) * quotientConstant n k ℓ 1 ε * quotient k ℓ κ ^ (((ℓ-k:ℕ):ℝ)+1) := by
  rw [quotient_scaled]
  exact scaled_sum_bound hk hkl hℓ one_pos hε hκ

/-- Lemma 3.14. Each summand is nonnegative, so the estimate of the
contraction gives Definition 3.12 with the same exponent. -/
theorem lemma_3_14 (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    LambdaExponent (quotient (n:=n) k ℓ) (((ℓ-k:ℕ):ℝ)+1) := by
  intro ε hε
  refine ⟨((k:ℝ)+1) * quotientConstant n k ℓ 1 ε,
    mul_pos (by positivity) (quotientConstant_pos hk hkl hℓ one_pos hε),fun κ hκ i ↦ ?_⟩
  have hnonneg (j : Fin n) : 0 ≤ partialCurvature (quotient k ℓ) κ j * κ j ^ 2 := by
    rw [quotient_scaled]
    exact scaled_term_nonneg hk hkl hℓ one_pos hκ.1 j
  exact (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)).trans
    (lemma_3_14_contraction hk hkl hℓ hε hκ)

theorem quotient_mem_lambda (hk : 1 ≤ k) (hkl : k < ℓ) (hℓ : ℓ ≤ n) :
    Lambda (quotient (n:=n) k ℓ) :=
  ⟨_,lemma_3_14 hk hkl hℓ⟩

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
