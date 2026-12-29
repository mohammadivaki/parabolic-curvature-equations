import ParabolicCurvature.StructureCone

/-! # Concavity from the unit level of a homogeneous function -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

variable {F : (Fin n → ℝ) → ℝ}

/-- Normalize the two endpoints independently and use the convexity of
the superlevel set at height one. -/
theorem Assumption31i.inverse_concave_of_level (h : Assumption31i F)
    (hl : ∀ x ∈ gammaPlus n, ∀ y ∈ gammaPlus n,
      inverseCurvature F x = 1 → inverseCurvature F y = 1 →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        1 ≤ inverseCurvature F (a • x + b • y)) :
    ConcaveOn ℝ (gammaPlus n) (inverseCurvature F) := by
  refine ⟨gammaPlus_convex n,?_⟩
  intro x hx y hy a b ha hb hab
  let G := inverseCurvature F
  have hx' : 0 < G x := h.inverse_positive hx
  have hy' : 0 < G y := h.inverse_positive hy
  let c := a * G x + b * G y
  have hc : 0 < c := by
    rcases ha.eq_or_lt with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx'.le) (mul_pos (by linarith) hy')
    exact add_pos_of_pos_of_nonneg (mul_pos h hx') (mul_nonneg hb hy'.le)
  have he {v : Fin n → ℝ} (hv : v ∈ gammaPlus n) : G ((G v)⁻¹ • v) = 1 := by
    exact (h.inverse_homogeneous hv (inv_pos.mpr (h.inverse_positive hv))).trans
      (inv_mul_cancel₀ (h.inverse_positive hv).ne')
  have hh := hl _ (gammaPlus_smul hx (inv_pos.mpr hx')) _ (gammaPlus_smul hy (inv_pos.mpr hy'))
    (he hx) (he hy) (a * G x / c) (b * G y / c) (by positivity) (by positivity)
    (by rw [← add_div]; exact div_self hc.ne')
  have hv : (a * G x / c) • ((G x)⁻¹ • x) + (b * G y / c) • ((G y)⁻¹ • y) =
      c⁻¹ • (a • x + b • y) := by
    rw [smul_smul,smul_smul,smul_add,smul_smul,smul_smul,
      show a * G x / c * (G x)⁻¹ = c⁻¹ * a by field_simp,
      show b * G y / c * (G y)⁻¹ = c⁻¹ * b by field_simp]
  rw [hv,h.inverse_homogeneous (gammaPlus_convex n hx hy ha hb hab) (inv_pos.mpr hc),
    le_inv_mul_iff₀ hc,mul_one] at hh
  exact hh

end ParabolicCurvature
