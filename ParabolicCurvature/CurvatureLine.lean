import Mathlib.Algebra.Order.Star.Real
import ParabolicCurvature.CurvatureSpectral

/-! # The matrix inverse along a line through a positive diagonal matrix -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace ParabolicCurvature

namespace Evolution

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {κ : Fin n → ℝ}

private theorem unitary_isUnit (U : unitary (SqMat n)) : IsUnit U.val :=
  ⟨⟨U.val,star U.val,U.property.2,U.property.1⟩,rfl⟩

private theorem positive_scalar_line {r : ℝ} (hr : 0 < r)
    {Y : SqMat n} (hy : Y.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, (r • (1 : SqMat n) + t • Y).PosDef := by
  let U := hy.eigenvectorUnitary
  have he (i : Fin n) : ∀ᶠ t : ℝ in 𝓝 0, 0 < r + t * hy.eigenvalues i :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.eventually
      (lt_mem_nhds (by simpa using hr))
  filter_upwards [eventually_all.mpr he] with t ht
  have hp := Matrix.PosDef.diagonal (d:=fun i ↦ r + t * hy.eigenvalues i) ht
  have hu := hp.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit (unitary_isUnit U))
  rw [← star_eq_conjTranspose,
    show diagonal (fun i ↦ r + t * hy.eigenvalues i) =
      r • (1 : SqMat n) + t • diagonal hy.eigenvalues by
        rw [← diagonal_one,← diagonal_smul,← diagonal_smul,diagonal_add]
        simp,
    mul_add,add_mul,mul_smul_comm,mul_one,smul_mul_assoc,U.property.2,
    mul_smul_comm,smul_mul_assoc,← real_spectral hy] at hu
  exact hu

theorem positive_diagonal_line (hκ : κ ∈ gammaPlus n)
    {Y : SqMat n} (hy : Y.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, (diagonal κ + t • Y).PosDef := by
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, t < κ i :=
    eventually_all.mpr fun i ↦ mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hκ i))
  obtain ⟨r, hr, h⟩ := (he.and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have hs : (diagonal κ - r • (1 : SqMat n)).PosSemidef := by
    rw [← diagonal_one,← diagonal_smul,diagonal_sub]
    apply Matrix.PosSemidef.diagonal
    intro i
    simpa using sub_nonneg.mpr (show r < κ i from hr i).le
  filter_upwards [positive_scalar_line h hy] with t ht
  simpa only [← add_assoc,sub_add_cancel] using Matrix.PosDef.posSemidef_add hs ht

def revLine (B Y : SqMat n) (t : ℝ) : Mat n := entries (B + t • Y)⁻¹

/-- Concavity of the scalar inverse controls the average of the two reciprocal
matrix speeds on opposite sides of the base point. -/
theorem inverse_line_midpoint {G : Mat n → ℝ} (hg : IsSpectral G F)
    (h : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (hκ : κ ∈ gammaPlus n) {Y : SqMat n} (hy : Y.IsHermitian) :
    ∀ᶠ t : ℝ in 𝓝 0, (G (revLine (diagonal κ) Y t))⁻¹ +
      (G (revLine (diagonal κ) Y (-t)))⁻¹ ≤ 2 * (G (revLine (diagonal κ) Y 0))⁻¹ := by
  have he := positive_diagonal_line hκ hy
  have ht : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by simpa using
    (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
  filter_upwards [he,ht.eventually he] with t h₁ h₂
  have hx : (fun i ↦ (diagonal κ + t • Y) i i) ∈ gammaPlus n :=
    fun _ ↦ h₁.diag_pos
  have hx' : (fun i ↦ (diagonal κ + (-t) • Y) i i) ∈ gammaPlus n :=
    fun _ ↦ h₂.diag_pos
  have hh := hc.2 hx hx' (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1/2:ℝ) • (fun i ↦ (diagonal κ + t • Y) i i) +
      (1/2:ℝ) • (fun i ↦ (diagonal κ + (-t) • Y) i i) = κ by
        ext i
        simp
        ring] at hh
  have hv : (G (revLine (diagonal κ) Y 0))⁻¹ = inverseCurvature F κ := by
    have hu := inverse_of_conjugate 1 hκ
    simp only [OneMemClass.coe_one,star_one,one_mul,mul_one] at hu
    simp only [revLine,zero_smul,add_zero,hu,hg.diagonal_eq (gammaPlus_inv hκ),inverseCurvature]
  rw [hv]
  refine (add_le_add (spectral_inverse_le hg h hc h₁)
    (spectral_inverse_le hg h hc h₂)).trans ?_
  simp only [smul_eq_mul] at hh
  linarith

end Evolution

end ParabolicCurvature
