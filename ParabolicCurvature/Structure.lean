import ParabolicCurvature.StructureBoundary
import ParabolicCurvature.StructureInverse
import ParabolicCurvature.StructureMonotone

/-! # Structural assumptions for Corollaries 3.4 and 3.5 -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

/-- The elementary speed, with its normalization as in Assumption 3.1,
satisfies both parts needed in the Euclidean and hyperbolic spaces. -/
theorem normalizedRoot_structure (hk : 1 ≤ k) (hkn : k ≤ n) :
    Assumption31i (normalizedRoot (n:=n) k) ∧ Assumption31ii (normalizedRoot (n:=n) k) :=
  ⟨normalizedRoot_structure_i hk hkn, normalizedRoot_inverse_concave hk hkn,
    fun _ hx ↦ normalizedRoot_inverse_boundary hk hkn hx⟩

/-- The factor multiplying both sides of the equation after taking the
k-th root of the prescribed k-th elementary symmetric polynomial. -/
def rootScale (n k : ℕ) : ℝ := n / (n.choose k:ℝ)^((k:ℝ)⁻¹)

theorem rootScale_positive (hk : 1 ≤ k) (hkn : k ≤ n) : 0 < rootScale n k := by
  have hn : 0 < n := by omega
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  exact div_pos (by positivity) (Real.rpow_pos_of_pos hc _)

theorem normalizedRoot_scale (hkn : k ≤ n) (hκ : κ ∈ gammaPlus n) :
    normalizedRoot k κ = rootScale n k * (sigma k κ)^((k:ℝ)⁻¹) := by
  rw [normalizedRoot, normalizedSigma, Real.div_rpow (sigma_pos hkn hκ).le (by positivity),
    rootScale, div_mul_eq_mul_div, mul_div_assoc]

theorem normalizedRoot_eq_iff (hk : 1 ≤ k) (hkn : k ≤ n) (hκ : κ ∈ gammaPlus n)
    {g : ℝ} (hg : 0 ≤ g) :
    normalizedRoot k κ = rootScale n k * g^((k:ℝ)⁻¹) ↔ sigma k κ = g := by
  rw [normalizedRoot_scale hkn hκ, mul_right_inj' (rootScale_positive hk hkn).ne',
    Real.rpow_left_inj (sigma_pos hkn hκ).le hg (by positivity)]

end ParabolicCurvature
