import ParabolicCurvature.DualSupportSmooth
import ParabolicCurvature.DualSupportDerivative

/-! # The contact identity for the polar body -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.DualSupport

open LabelFlow Continuation Space

variable {n : ℕ} {h : Ambient n → ℝ} {x y : Directions n} {u : ℝ → Ambient n → ℝ}
    {I : Set ℝ} {t : ℝ} {v : Ambient n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 650000


open InnerProductSpace

theorem Strict.derivative (H : Strict h) (x : Directions n) (v : Ambient n) :
    fderiv ℝ (dual h) (ray h x).val v =
      (h x.val)⁻¹ * ⟪x.val,v⟫ - dual h (ray h x).val * ⟪(ray h x).val,v⟫ := by
  let y := ray h x
  have hm : IsLocalMin (fun r : ℝ => ‖RadialSlice.ray y v r‖ *
      dual h (RadialSlice.ray y v r) * h x.val - ⟪RadialSlice.ray y v r,x.val⟫) 0 :=
    Eventually.of_forall fun r => by
      dsimp only [y]
      rw [RadialSlice.ray_zero,unit_norm,one_mul,H.incidence,sub_self]
      exact sub_nonneg.mpr (H.supporting_ambient x _)
  have he := hm.hasDerivAt_eq_zero ((((RadialSlice.norm_ray_deriv y v).mul
    (Newton.along (H.dual_smooth y) v)).mul_const (h x.val)).sub
      ((RadialSlice.ray_deriv y v).inner ℝ (hasDerivAt_const _ x.val)))
  simp only [RadialSlice.ray_zero,zero_smul,add_zero,inner_zero_right,zero_add,unit_norm,one_mul,
    real_inner_comm x.val v,sub_eq_zero] at he
  rw [← he,mul_comm _ (h x.val),inv_mul_cancel_left₀ (H.pos x).ne']
  unfold y
  ring

theorem Strict.radial_zero (H : Strict h) (x : Directions n) :
    fderiv ℝ (dual h) (ray h x).val (ray h x).val = 0 := by
  rw [H.derivative,real_inner_self_eq_norm_sq,unit_norm,one_pow,mul_one,
    real_inner_comm (ray h x).val x.val,H.incidence,mul_comm _ (h x.val),inv_mul_cancel_left₀ (H.pos x).ne',sub_self]

theorem Strict.position (H : Strict h) (x : Directions n) :
    inverseGauss (dual h) (ray h x).val = (h x.val)⁻¹ • x.val := by
  apply ext_inner_right ℝ
  intro v
  rw [gauss_pair,H.radial_zero,H.derivative,real_inner_smul_left]
  ring

theorem Strict.gauss_ne (H : Strict h) (y : Directions n) :
    inverseGauss (dual h) y.val ≠ 0 := by
  intro he
  have hh := inner_gauss (dual h) y
  rw [he,inner_zero_left] at hh
  exact (H.dual_pos y).ne hh

theorem Strict.reverse (H : Strict h) (x : Directions n) :
    ray (dual h) (ray h x) = x := by
  rw [ray,H.position,directionOf_pos_smul (inv_pos.mpr (H.pos x))]

theorem Strict.reverse' (H : Strict h) (y : Directions n) :
    ray h (ray (dual h) y) = y := by
  obtain ⟨x,rfl⟩ := H.bijective.2 y
  rw [H.reverse]


end ParabolicCurvature.Analysis.DualSupport
