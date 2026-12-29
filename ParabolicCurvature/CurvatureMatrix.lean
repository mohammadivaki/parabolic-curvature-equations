import ParabolicCurvature.CurvatureJet
import ParabolicCurvature.CurvatureSecond

/-! # The matrix inverse concavity inequality (5.1) -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace ParabolicCurvature

namespace Evolution

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {κ : Fin n → ℝ}

private theorem reciprocal_diagonal (hκ : κ ∈ gammaPlus n) :
    (diagonal (fun i ↦ (κ i)⁻¹))⁻¹ = diagonal κ := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  simp [fun i ↦ (hκ i).ne']

private theorem revLine_tangent {B : SqMat n} (hb : B.PosDef) (Z : SqMat n) :
    B⁻¹ * (-(B * Z * B)) * B⁻¹ = -Z := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit
  rw [mul_neg,neg_mul,← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul _ hd,
    one_mul,mul_assoc,Matrix.mul_nonsing_inv _ hd,mul_one]

private theorem revLine_acceleration {B : SqMat n} (hb : B.PosDef) (Z : SqMat n) :
    B⁻¹ * (-(B * Z * B)) * B⁻¹ * (-(B * Z * B)) * B⁻¹ = Z * B * Z := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hb.isUnit
  rw [revLine_tangent hb,neg_mul_neg,mul_assoc,mul_assoc,Matrix.mul_nonsing_inv _ hd,
    mul_one,← mul_assoc]

theorem matrix_inverse_concavity {G : Mat n → ℝ} (hg : IsSpectral G F)
    (h : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (hκ : κ ∈ gammaPlus n) (hs : ContDiffAt ℝ ∞ G (entries (diagonal κ)))
    {Z : SqMat n} (hz : Z.IsHermitian) :
    let A := entries (diagonal κ)
    let B := diagonal (fun i ↦ (κ i)⁻¹)
    2 / G A * (D (entries Z) G A)^2 ≤
      fderiv ℝ (fderiv ℝ G) A (entries Z) (entries Z) + 2 * D (entries (Z * B * Z)) G A := by
  let A := entries (diagonal κ)
  let B := diagonal (fun i ↦ (κ i)⁻¹)
  let Y := -(B * Z * B)
  have hb : B.PosDef := PosDef.diagonal (gammaPlus_inv hκ)
  have hy : Y.IsHermitian := by
    apply IsHermitian.neg
    unfold IsHermitian
    rw [conjTranspose_mul,conjTranspose_mul,hb.isHermitian.eq,hz.eq,mul_assoc]
  have h₀ : revLine B Y 0 = A := by
    simp only [revLine,zero_smul,add_zero,B,A,reciprocal_diagonal hκ]
  have h₁ : D (1:ℝ) (revLine B Y) 0 = entries Z := by
    rw [revLine_first hb,revLine_tangent hb,neg_neg]
  have h₂ : D (1:ℝ) (D (1:ℝ) (revLine B Y)) 0 =
      entries (Z * B * Z) + entries (Z * B * Z) := by
    have hh := revLine_second (gammaPlus_inv hκ) hy
    dsimp only [Y] at hh
    rw [revLine_acceleration hb] at hh
    exact hh
  have hreg : ContDiffAt ℝ ∞ G (revLine B Y 0) := by rw [h₀]; exact hs
  have hp : 0 < G (revLine B Y 0) := by
    rw [h₀,hg.diagonal_eq hκ]
    exact h.positive _ hκ
  have ht := reciprocal_midpoint (hreg.comp _ (revLine_reg hb Y)) hp
    (inverse_line_midpoint hg h hc (gammaPlus_inv hκ) hy)
  rw [DD_comp _ _ hreg (revLine_reg hb Y), D_comp _ (diff hreg) (diff (revLine_reg hb Y)),
    Function.comp_apply,h₀,h₁,h₂] at ht
  simp only [D,map_add] at ht ⊢
  linarith


namespace Curvature

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {c : Chart n U V}

theorem frame_entries (hf : c.Frame) :
    field c.A c.z = entries (Matrix.diagonal c.κ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [field,entries,hf.principal,Chart.δ]
  simp [field,entries,hf.principal,Chart.δ,hij]

theorem spectral_value (f : Curvature c) (hf : c.Frame) (hg : IsSpectral f.F F)
    (hκ : c.κ ∈ gammaPlus n) : f.value c.z = F c.κ := by
  rw [value,Function.comp_apply,frame_entries hf,hg.diagonal_eq hκ]

/-- Equation (5.1) in the principal frame of the evolving hypersurface. -/
theorem inequality_5_1 (f : Curvature c) (hf : c.Frame) (hg : IsSpectral f.F F)
    (h : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (hκ : c.κ ∈ gammaPlus n) (η : Mat n) (hη : ∀ i j, η i j = η j i) :
    2 / f.value c.z * (∑ i, f.w i * η i i)^2 ≤
      fderiv ℝ (fderiv ℝ f.F) (field c.A c.z) η η +
        2 * ∑ i, f.w i * ∑ j, (c.κ j)⁻¹ * η i j * η j i := by
  let Z := Matrix.of η
  have hz : Z.IsHermitian := by
    ext i j
    simp [Z,hη j i]
  have hs := f.smooth
  rw [frame_entries hf] at hs
  have ht := matrix_inverse_concavity hg h hc hκ hs hz
  dsimp only at ht
  rw [← frame_entries hf, f.diagonal, f.diagonal] at ht
  have he (i : Fin n) : entries (Z * Matrix.diagonal (fun j ↦ (c.κ j)⁻¹) * Z) i i =
      ∑ j, (c.κ j)⁻¹ * η i j * η j i := by
    rw [entries,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal,mul_comm (Z i j)]
    rfl
  simp only [he] at ht
  exact ht

end Curvature

end Evolution

end ParabolicCurvature
