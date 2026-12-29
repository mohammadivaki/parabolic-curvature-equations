import ParabolicCurvature.QuotientSigma

/-! # Adjacent symmetric polynomials on the truncated positive cone -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

theorem sigma_step_count (p : ℕ) (hε : 0 < ε) (hκ : κ ∈ gammaEps ε) :
    ((n-p:ℕ):ℝ) * sigma p κ ≤ ((n:ℝ) / ε) * sigma (p+1) κ := by
  have hh (i : Fin n) : sigmaOmit p κ i ≤ sigma (p+1) κ / ε := by
    rw [le_div_iff₀ hε,mul_comm,sigma_succ p κ i]
    exact (mul_le_mul_of_nonneg_right (hκ.2 i) (sigmaOmit_nonneg p hκ.1 i)).trans
      (le_add_of_nonneg_left (sigmaOmit_nonneg (p+1) hκ.1 i))
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ hh i
  rw [sum_omit,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  convert hs using 1
  ring

theorem sigma_step (hp : p < n) (hε : 0 < ε) (hκ : κ ∈ gammaEps ε) :
    sigma p κ ≤ ((n:ℝ) / ε) * sigma (p+1) κ := by
  have hl : (1:ℝ) ≤ ((n-p:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n-p by omega)
  exact (le_mul_of_one_le_left (sigma_nonneg p hκ.1) hl).trans (sigma_step_count p hε hκ)

theorem sigma_iterate (hpl : p ≤ ℓ) (hℓ : ℓ ≤ n) (hε : 0 < ε) (hκ : κ ∈ gammaEps ε) :
    sigma p κ ≤ ((n:ℝ) / ε) ^ (ℓ-p) * sigma ℓ κ := by
  induction ℓ, hpl using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Nat.succ_sub hj,pow_succ,mul_assoc]
    exact (ih (Nat.le_of_succ_le hℓ)).trans
      (mul_le_mul_of_nonneg_left (sigma_step hℓ hε hκ) (by positivity))

end ParabolicCurvature
