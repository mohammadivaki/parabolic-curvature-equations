import ParabolicCurvature.DualSupportBasic
import ChristoffelMinkowski.ConeSupport

/-! # The angular derivative of the inverse Gauss map -/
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

theorem smooth_gauss (hs : Newton.Smooth h) (x : Directions n) :
    ContDiffAt ℝ ∞ (inverseGauss h) x.val := by
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  have hd := (hs x).fderiv_right (m:=∞) (by simp)
  exact ((hs x).smul contDiffAt_id).add
    ((L.contDiff.contDiffAt.comp _ hd).sub ((hd.clm_apply contDiffAt_id).smul contDiffAt_id))

theorem gauss_pair (h : Ambient n → ℝ) (z w : Ambient n) :
    ⟪inverseGauss h z,w⟫ = (h z - fderiv ℝ h z z) * ⟪z,w⟫ + fderiv ℝ h z w := by
  simp only [inverseGauss,inner_add_left,inner_sub_left,real_inner_smul_left,toDual_symm_apply]
  ring

theorem derivative_gauss (hs : Newton.Smooth h) (x : Directions n) {v : Ambient n}
    (hv : ⟪x.val,v⟫ = 0) : fderiv ℝ (inverseGauss h) x.val v =
      (Short.state h x.val).2.2 v := by
  refine ext_inner_right ℝ fun w => ?_
  have hw := hasDerivAt_const (0 : ℝ) w
  have hL := Newton.along ((hs x).fderiv_right (m:=∞) (by simp)) v
  have hg := (Newton.along (smooth_gauss hs x) v).inner ℝ hw
  have hx := RadialSlice.ray_deriv x v
  have hd := (((Newton.along (hs x) v).sub (hL.clm_apply hx)).mul
    (hx.inner ℝ hw)).add (hL.clm_apply hw)
  simp_rw [gauss_pair] at hg
  have he := hg.unique hd
  simp only [RadialSlice.ray_zero,zero_smul,add_zero,inner_zero_right,zero_add,map_zero,
    mul_zero,Pi.sub_apply] at he
  rw [he]
  simp only [Short.state,Short.shape_apply,Short.jet,Newton.project,hv,zero_smul,sub_zero,
    inner_sub_left,inner_add_left,real_inner_smul_left,inner_add_right,real_inner_smul_right,
    Newton.raise_inner]
  rw [real_inner_comm w (Newton.raise _),Newton.raise_inner]
  ring

theorem tangent_state (h : Ambient n → ℝ) (x : Directions n) (v : Ambient n) :
    ⟪x.val,(Short.state h x.val).2.2 v⟫ = 0 :=
  Newton.project_normal (unit_norm x) _

theorem derivative_norm (x : Directions n) (v : Ambient n) :
    fderiv ℝ (fun z : Ambient n => ‖z‖) x.val v = ⟪x.val,v⟫ :=
  (Newton.along (contDiffAt_norm ℝ (n:=∞) (tube_ne (tube_sphere n x.prop))) v).unique
    (RadialSlice.norm_ray_deriv x v)

theorem derivative_angle {z : Ambient n} (hz : z ≠ 0) (v : Ambient n) :
    fderiv ℝ angle z v = ‖z‖⁻¹ • Short.projection (angle z) v := by
  let y : Directions n := ⟨_,angle_unit hz⟩
  have ht : ⟪y.val,fderiv ℝ angle z v⟫ = 0 := Cone.unit_tangent hz v
  refine ext_inner_right ℝ fun w => ?_
  have he : ⟪fderiv ℝ angle z v,Short.projection y.val w⟫ =
      ‖z‖⁻¹ * ⟪v,Short.projection y.val w⟫ :=
    Cone.unit_component hz _ _ (Newton.project_normal (unit_norm y) _)
  rw [Short.projection_apply,Newton.project,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm y.val (fderiv ℝ angle z v),ht,mul_zero,
    sub_zero] at he
  change _ = ⟪‖z‖⁻¹ • Short.projection y.val v,w⟫
  rw [he,Short.projection_apply,Newton.project,real_inner_smul_left,inner_sub_left,
    real_inner_smul_left,real_inner_comm y.val v,mul_comm ⟪y.val,w⟫]

def angular (h : Ambient n → ℝ) (z : Ambient n) :=
  ‖z‖ • angle (inverseGauss h (angle z))

theorem angular_apply (H : Strict h) (x : Directions n) :
    angular h x.val = (ray h x).val := by
  rw [angular,unit_norm,one_smul,H.angle]
  simp only [angle,unit_norm,inv_one,one_smul]

theorem angular_smooth (H : Strict h) (x : Directions n) :
    ContDiffAt ℝ ∞ (angular h) x.val := by
  have hn := tube_ne (tube_sphere n x.prop)
  have he : angle x.val = x.val := by simp [angle]
  have hs := smooth_gauss H.smooth x
  have hr := angle_smooth (H.ne x)
  rw [← he] at hs hr
  exact (contDiffAt_norm ℝ hn).smul
    (hr.comp (f:=inverseGauss h ∘ angle) _ (hs.comp (f:=angle) _ (angle_smooth hn)))


end ParabolicCurvature.Analysis.DualSupport
