import ParabolicCurvature.StructureDefs

/-! # The positive cone and Euler's identity -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}

variable {F : (Fin n → ℝ) → ℝ}

theorem gammaPlus_open (n : ℕ) : IsOpen (gammaPlus n) := by
  rw [show gammaPlus n = ⋂ i : Fin n, {κ : Fin n → ℝ | 0 < κ i} by ext; simp [gammaPlus]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)

theorem gammaPlus_convex (n : ℕ) : Convex ℝ (gammaPlus n) := by
  intro x hx y hy a b ha hb hab i
  change 0 < a * x i + b * y i
  rcases ha.eq_or_lt with h|h
  · have hb' : 0 < b := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hx i).le) (mul_pos hb' (hy i))
  exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)

theorem gammaPlus_smul (hκ : κ ∈ gammaPlus n) (hc : 0 < c) : c • κ ∈ gammaPlus n :=
  fun i ↦ mul_pos hc (hκ i)

theorem gammaPlus_inv (hκ : κ ∈ gammaPlus n) : (fun i ↦ (κ i)⁻¹) ∈ gammaPlus n :=
  fun i ↦ inv_pos.mpr (hκ i)

theorem Assumption31i.euler (h : Assumption31i F) (hκ : κ ∈ gammaPlus n) :
    (∑ i, partialCurvature F κ i * κ i) = F κ := by
  have hd : HasDerivAt (fun t : ℝ ↦ t • κ) κ 1 := by
    have hh := (hasDerivAt_id' (1:ℝ)).smul_const κ
    rw [one_smul] at hh
    exact hh
  have hm := ((h.smooth κ hκ).differentiableAt (by simp)).hasFDerivAt
  have hh := hm.comp_hasDerivAt_of_eq _ hd (by simp)
  have he := hh.unique (((hasDerivAt_id' (1:ℝ)).mul_const (F κ)).congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    exact h.homogeneous κ hκ t ht))
  rw [one_mul] at he
  have hc : (∑ i, κ i • Pi.single i (1:ℝ)) = κ := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply, mul_ite]
  rw [← he]
  exact (by
    have hx := congrArg (fderiv ℝ F κ) hc
    simp only [map_sum,map_smul,smul_eq_mul] at hx
    simpa only [partialCurvature,mul_comm] using hx)

theorem Assumption31i.inverse_positive (h : Assumption31i F) (hκ : κ ∈ gammaPlus n) :
    0 < inverseCurvature F κ := inv_pos.mpr (h.positive _ (gammaPlus_inv hκ))

theorem Assumption31i.inverse_homogeneous (h : Assumption31i F)
    (hκ : κ ∈ gammaPlus n) (hc : 0 < c) :
    inverseCurvature F (c • κ) = c * inverseCurvature F κ := by
  have he : (fun i ↦ ((c • κ) i)⁻¹) = c⁻¹ • (fun i ↦ (κ i)⁻¹) := by
    ext i
    simp [mul_comm]
  rw [inverseCurvature,he,h.homogeneous _ (gammaPlus_inv hκ) _ (inv_pos.mpr hc),
    mul_inv,inv_inv,inverseCurvature]

end ParabolicCurvature
