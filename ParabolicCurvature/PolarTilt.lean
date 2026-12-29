import ParabolicCurvature.PolarProjective
import ParabolicCurvature.PolarPower

/-! # Bounds for the tilt on a closed annulus -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}

variable {m : CurvedLaw} {w d : ℝ → ℝ} {J : Set ℝ} {u : Ambient n → ℝ} {x : Directions n}
    {a b : ℝ}
open Real

theorem cosh_projective (hm : m.σ = -1) : Projective m cosh sinh (Ioi 0) := by
  refine ⟨cosh_warping,fun r _ => Real.hasDerivAt_cosh r,fun r _ => ?_⟩
  have hh := (Real.hasDerivAt_sinh r).div (Real.hasDerivAt_cosh r) (cosh_pos r).ne'
  simp only [← sq,cosh_sq_sub_sinh_sq] at hh
  rw [hm,neg_neg]
  exact hh

theorem sinh_projective : Projective .riemannian sinh cosh (Ioi 0) := by
  refine ⟨sinh_warping,fun r _ => Real.hasDerivAt_sinh r,fun r hr => ?_⟩
  have hh := (Real.hasDerivAt_cosh r).div (Real.hasDerivAt_sinh r) (sinh_pos_iff.mpr hr).ne'
  rw [show sinh r * sinh r - cosh r * cosh r = -1 by nlinarith [cosh_sq_sub_sinh_sq r]] at hh
  exact hh

theorem sin_projective : Projective .riemannian sin cos (Ioo 0 (π/2)) := by
  refine ⟨sin_warping,fun r _ => Real.hasDerivAt_sin r,fun r hr => ?_⟩
  have hh := (Real.hasDerivAt_cos r).div (Real.hasDerivAt_sin r) (sin_warping.pos r hr).1.ne'
  rw [show -sin r * sin r - cos r * cos r = -1 by nlinarith [sin_sq_add_cos_sq r]] at hh
  exact hh

theorem cosh_tilt_algebra {r b v P : ℝ} (hv : 0 < v) (hp : 0 ≤ P)
    (he : cosh r ^ 2 * v ^ 2 = cosh r ^ 2 + -1 * P)
    (hb : (sinh r / cosh r)^2 + P / cosh r ^ 4 ≤ (sinh b / cosh b)^2) :
    v ∈ Icc (cosh b)⁻¹ 1 := by
  have hr := Real.cosh_pos r
  have hc := Real.cosh_pos b
  constructor
  · have eq (z : ℝ) : (sinh z / cosh z) ^ 2 = 1 - 1 / cosh z ^ 2 := by
      have := cosh_pos z
      field_simp
      linarith [cosh_sq_sub_sinh_sq z]
    rw [eq,eq] at hb
    have hh : 1 / cosh b ^ 2 ≤ v^2 / cosh r ^ 2 := by
      have heq : v^2 / cosh r ^ 2 = 1 / cosh r ^ 2 - P / cosh r ^ 4 := by
        field_simp
        linarith
      linarith
    have hi : (cosh b)⁻¹ ^ 2 ≤ v ^ 2 := by
      rw [inv_pow,← one_div]
      exact hh.trans (div_le_self (sq_nonneg v) (one_le_pow₀ (one_le_cosh _) ))
    exact le_of_sq_le_sq hi hv.le
  · have hi : v^2 ≤ 1^2 := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
      linarith
    exact le_of_sq_le_sq hi one_pos.le

theorem cosh_tilt_bound (hm : m.σ = -1) (u : Ambient n → ℝ) (hs : Newton.Smooth u)
    (hr : ∀ x : Directions n, u x.val ∈ Icc a b)
    (hz : ∀ x : Directions n, data u x.val ∈ admissible m cosh sinh (Ioi 0) n)
    (x : Directions n) : tilt m cosh (data u x.val) ∈ Icc (cosh b)⁻¹ 1 := by
  have W := cosh_projective hm
  have hb (y : Directions n) : ratio cosh sinh (u y.val) ≤ ratio cosh sinh b := by
    unfold ratio
    rw [div_le_div_iff₀ (cosh_pos _) (cosh_pos _)]
    have hh := sinh_nonneg_iff.mpr (sub_nonneg.mpr (hr y).2)
    rw [sinh_sub] at hh
    linarith
  have he := tilt_sq cosh_warping (hz x).1
  rw [hm,tangential_data] at he
  exact cosh_tilt_algebra (tilt_pos cosh_warping (hz x).1)
    (real_inner_self_nonneg) he (ratio_support_bound W hs hz hb x)

end ParabolicCurvature.Analysis.Polar
