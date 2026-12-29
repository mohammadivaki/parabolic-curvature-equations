import ParabolicCurvature.PolarRecoveryRadial
import ParabolicCurvature.CurvedShapeBasic

/-! # The angular change of variables on the ambient annulus -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open InnerProductSpace Real RoundSphere ParabolicCurvature.Evolution

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b : ℝ} {m : CurvedLaw} {s : Ambient n → ℝ}
    {x : Directions n} {Z : Geometry n m a b} {h k : Ambient n}

namespace Recovery

open LabelFlow Continuation Space

variable {u : Ambient n → ℝ} {χ : ℝ → ℝ} {r : ℝ} {y : Directions n}

theorem scale_of_radial (h : ∀ y, u y = u (directionOf y).val) (hr : 0 < r)
    (v : Ambient n) : u (r • v) = u v := by
  by_cases hv : v = 0
  · rw [hv,smul_zero]
  have he := directionOf_pos_smul (mul_pos hr (norm_pos_iff.mpr hv)) (directionOf v)
  rw [← smul_smul,norm_smul_directionOf] at he
  rw [h (r • v),he,← h v]

theorem scale_derivative (hs : ∀ {r : ℝ}, 0 < r → ∀ v, s (r • v) = s v)
    (hr : 0 < r) (v : Ambient n) :
    r • fderiv ℝ s (r • v) = fderiv ℝ s v := by
  rw [← fderiv_comp_smul,show (fun x => s (r • x)) = s from funext (hs hr)]

theorem radial_zero (hs : ∀ {r : ℝ}, 0 < r → ∀ v, s (r • v) = s v)
    (hd : Newton.Smooth s) (y : Directions n) : fderiv ℝ s y.val y.val = 0 := by
  have he : HasDerivAt (fun t : ℝ => s (y.val + t • y.val))
      (fderiv ℝ s y.val y.val) 0 := Geometry.At.line_derivative (hd y) y.val
  refine he.unique ((hasDerivAt_const (0:ℝ) (s y.val)).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
  simpa only [add_smul,one_smul] using hs (show 0 < 1+t by linarith) y.val

theorem position_ray (hs : ∀ {r : ℝ}, 0 < r → ∀ v, s (r • v) = s v)
    (hd : Newton.Smooth s) (hr : 0 < r) (y : Directions n) :
    position (input s (r • y.val)) = inverseGauss s y.val := by
  have he : r • Newton.raise (fderiv ℝ s (r • y.val)) =
      (toDual ℝ (Ambient n)).symm (fderiv ℝ s y.val) := by
    apply ext_inner_right ℝ
    intro v
    rw [real_inner_smul_left,real_inner_comm,Newton.raise_inner,
      toDual_symm_apply,← smul_eq_mul,← smul_apply,scale_derivative hs hr]
  simp only [position,input,hs hr,angle_smul y hr,norm_smul,Real.norm_eq_abs,
    abs_of_pos hr,norm_eq_of_mem_sphere,mul_one,he,inverseGauss,radial_zero hs hd,
    zero_smul,sub_zero]

theorem position_unit (hs : ∀ {r : ℝ}, 0 < r → ∀ v, s (r • v) = s v)
    (hd : Newton.Smooth s) (y : Directions n) :
    position (input s y.val) = inverseGauss s y.val := by
  simpa using position_ray hs hd one_pos y

theorem position_offZero (hs : ∀ {r : ℝ}, 0 < r → ∀ v, s (r • v) = s v)
    (hd : Newton.Smooth s) {v : Ambient n} (hv : v ≠ 0) :
    position (input s v) = inverseGauss s (directionOf v).val := by
  have he := position_ray hs hd (norm_pos_iff.mpr hv) (directionOf v)
  rwa [norm_smul_directionOf] at he

theorem composition (hs : ∀ {r : ℝ}, 0 < r → ∀ v, s (r • v) = s v)
    (hd : Newton.Smooth s) (hu : ∀ v, u v = u (directionOf v).val) (hr : 0 < r)
    (he : ∀ y : Directions n, u (angle (inverseGauss s y.val)) = χ (‖inverseGauss s y.val‖⁻¹))
    (y : Directions n) :
    (u ∘ (r • (direction ∘ input s))) =ᶠ[𝓝 y.val] height χ ∘ input s := by
  filter_upwards [(offZero_open n).mem_nhds (offZero_dir y)] with v hv
  change u (r • (‖v‖ • angle (position (input s v)))) = χ (‖position (input s v)‖⁻¹)
  rw [scale_of_radial hu hr,scale_of_radial hu (norm_pos_iff.mpr hv),
    position_offZero hs hd hv,he]

end Recovery

end ParabolicCurvature.Analysis.Polar
