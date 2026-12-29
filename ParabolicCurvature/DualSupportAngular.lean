import ParabolicCurvature.DualSupportDerivative

/-! # The angular change of variables is a local diffeomorphism -/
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


theorem Strict.derivative_angular (H : Strict h) (x : Directions n) (v : Ambient n) :
    fderiv ℝ (angular h) x.val v =
      ⟪x.val,v⟫ • (ray h x).val + dual h (ray h x).val • Short.projection (ray h x).val
        ((Short.state h x.val).2.2 (Short.projection x.val v)) := by
  have hn := tube_ne (tube_sphere n x.prop)
  have he : ParabolicCurvature.angle x.val = x.val := by simp [ParabolicCurvature.angle]
  have hw := Newton.along (angle_smooth hn) v
  have ha := derivative_angle hn v
  rw [unit_norm,inv_one,one_smul,he] at ha
  have hG := (smooth_gauss H.smooth x).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (inverseGauss h) (ParabolicCurvature.angle (x.val + (0:ℝ) • v)) := by
    simpa only [zero_smul,add_zero,he] using hG
  have ht := hs.hasFDerivAt.comp_hasDerivAt 0 hw
  have hr : DifferentiableAt ℝ ParabolicCurvature.angle (inverseGauss h (ParabolicCurvature.angle (x.val + (0:ℝ) • v))) := by
    rw [zero_smul,add_zero,he]
    exact (angle_smooth (H.ne x)).differentiableAt (by simp)
  have hd := hr.hasFDerivAt.comp_hasDerivAt 0 ht
  have hh := (Newton.along (angular_smooth H x) v).unique
    ((RadialSlice.norm_ray_deriv x v).smul hd)
  simp only [zero_smul,add_zero,he,RadialSlice.ray_zero,unit_norm,one_smul,
    ha,
    derivative_angle (H.ne x),← H.angle,← H.value] at hh
  rw [hh,add_comm,derivative_gauss H.smooth x (show ⟪x.val,Short.projection x.val v⟫ = 0 from
    Newton.project_normal (unit_norm x) v)]

theorem Strict.derivative_tangent (H : Strict h) (x : Directions n)
    (hv : ⟪x.val,v⟫ = 0) :
    fderiv ℝ (angular h) x.val v = dual h (ray h x).val • Short.projection (ray h x).val
        ((Short.state h x.val).2.2 v) := by
  rw [H.derivative_angular,hv,zero_smul,zero_add,Short.projection_apply x.val,
    Newton.project,hv,zero_smul,sub_zero]

theorem Strict.radial_component (H : Strict h) (x : Directions n) (v : Ambient n) :
    ⟪(ray h x).val,fderiv ℝ (angular h) x.val v⟫ = ⟪x.val,v⟫ := by
  rw [H.derivative_angular,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,unit_norm,one_pow,mul_one,Short.projection_apply,
    Newton.project_normal (unit_norm _),mul_zero,add_zero]

theorem Strict.quadratic (H : Strict h) (x : Directions n) {v : Ambient n}
    (hv : ⟪x.val,v⟫ = 0) (hn : v ≠ 0) : 0 < ⟪v,(Short.state h x.val).2.2 v⟫ := by
  let w : Directions n := ⟨_,angle_unit hn⟩
  have hw : ⟪x.val,w.val⟫ = 0 := by
    change ⟪x.val,‖v‖⁻¹ • v⟫ = 0
    rw [real_inner_smul_right,hv,mul_zero]
  have hp : 0 < ⟪‖v‖⁻¹ • v,(Short.state h x.val).2.2 (‖v‖⁻¹ • v)⟫ := (H.jet x).2 w hw
  rw [map_smul,real_inner_smul_left,real_inner_smul_right] at hp
  have hr := inv_pos.mpr (norm_pos_iff.mpr hn)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp hr.le) hr.le

theorem Strict.bijective_derivative (H : Strict h) (x : Directions n) :
    Function.Bijective (fderiv ℝ (angular h) x.val) := by
  let A := fderiv ℝ (angular h) x.val
  have hker (v : Ambient n) (hv : A v = 0) : v = 0 := by
    have ho : ⟪x.val,v⟫ = 0 := (H.radial_component x v).symm.trans (by rw [show
      fderiv ℝ (angular h) x.val v = 0 from hv,inner_zero_right])
    have he := (H.derivative_tangent x ho).symm.trans hv
    have hh := (smul_eq_zero.mp he).resolve_left (H.dual_pos _).ne'
    rw [Short.projection_apply,Newton.project,sub_eq_zero] at hh
    have hc := tangent_state h x v
    rw [hh,real_inner_smul_right,real_inner_comm (ray h x).val x.val,H.incidence] at hc
    have hz := (mul_eq_zero.mp hc).resolve_right (mul_pos (H.dual_pos _) (H.pos _)).ne'
    by_contra hn
    have hp := H.quadratic x ho hn
    rw [hh,hz,zero_smul,inner_zero_right] at hp
    exact (lt_irrefl _ hp)
  have hi : Function.Injective A.toLinearMap := by
    intro v w he
    exact sub_eq_zero.mp (hker _ (by rw [map_sub]; exact sub_eq_zero.mpr he))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩


end ParabolicCurvature.Analysis.DualSupport
