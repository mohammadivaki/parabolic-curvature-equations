import ParabolicCurvature.CurvatureLine

/-! # First and second derivatives of the inverse matrix along the line -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace ParabolicCurvature

namespace Evolution

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {κ : Fin n → ℝ}

private def entryMap : SqMat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap
    { toFun := entries
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable {B Y : SqMat n}

theorem revLine_reg (hb : B.PosDef) (Y : SqMat n) :
    ContDiffAt ℝ ∞ (revLine B Y) 0 := by
  let L : ℝ → SqMat n := fun t ↦ B + t • Y
  have hL : ContDiffAt ℝ ∞ L 0 := by unfold L; fun_prop
  have hi : ContDiffAt ℝ ∞ (Ring.inverse : SqMat n → SqMat n) (L 0) := by
    rw [show L 0 = hb.isUnit.unit.val by simp [L]]
    exact contDiffAt_ringInverse ℝ _
  have hh := entryMap.contDiff.contDiffAt.comp (0:ℝ) (hi.comp _ hL)
  unfold revLine
  simpa only [Function.comp_def,Matrix.nonsing_inv_eq_ringInverse] using! hh

private theorem inv_line_deriv {t : ℝ} (h : (B + t • Y).PosDef) :
    HasDerivAt (fun r : ℝ ↦ (B + r • Y)⁻¹) (-((B + t • Y)⁻¹ * Y * (B + t • Y)⁻¹)) t := by
  have hL : HasDerivAt (fun r : ℝ ↦ B + r • Y) Y t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const Y).const_add B
  have hd := (hasFDerivAt_ringInverse (𝕜:=ℝ) h.isUnit.unit).comp_hasDerivAt_of_eq _ hL
    h.isUnit.unit_spec
  simp only [Function.comp_def,← Ring.inverse_unit,h.isUnit.unit_spec,← Matrix.nonsing_inv_eq_ringInverse] at hd
  exact hd

theorem revLine_deriv {t : ℝ} (h : (B + t • Y).PosDef) :
    HasDerivAt (revLine B Y) (entries (-((B + t • Y)⁻¹ * Y * (B + t • Y)⁻¹))) t :=
  entryMap.hasFDerivAt.comp_hasDerivAt _ (inv_line_deriv h)

theorem revLine_first (hb : B.PosDef) (Y : SqMat n) :
    D (1:ℝ) (revLine B Y) 0 = entries (-(B⁻¹ * Y * B⁻¹)) := by
  simpa only [zero_smul,add_zero] using!
    (revLine_deriv (B:=B) (Y:=Y) (t:=0) (by simpa using hb)).deriv

theorem revLine_second (hκ : κ ∈ gammaPlus n) (hy : Y.IsHermitian) :
    let B := diagonal κ
    D (1:ℝ) (D (1:ℝ) (revLine B Y)) 0 =
      entries (B⁻¹ * Y * B⁻¹ * Y * B⁻¹ + B⁻¹ * Y * B⁻¹ * Y * B⁻¹) := by
  let B := diagonal κ
  have hb : B.PosDef := PosDef.diagonal hκ
  have hd := inv_line_deriv (B:=B) (Y:=Y) (t:=0) (by simpa using hb)
  have he := entryMap.hasFDerivAt.comp_hasDerivAt _ ((hd.mul_const Y).fun_mul hd).neg
  have hv : D (1:ℝ) (revLine B Y) =ᶠ[𝓝 0] fun r : ℝ ↦
      entryMap (-((B + r • Y)⁻¹ * Y * (B + r • Y)⁻¹)) := by
    filter_upwards [positive_diagonal_line hκ hy] with r hr
    exact (revLine_deriv hr).deriv
  dsimp only
  rw [D_congr _ hv]
  simp only [zero_smul,add_zero,neg_mul,mul_neg,neg_add,neg_neg,mul_assoc] at he ⊢
  exact he.deriv

end Evolution

end ParabolicCurvature
