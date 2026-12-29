import ParabolicCurvature.SphericalGeometry

/-! # The geodesic sphere of radius r about the north pole -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Real

namespace ParabolicCurvature

variable {n : ℕ} {a b c q r : ℝ}

namespace RoundSphere

def point (r : ℝ) (u : Ambient n) :=
  sin r • equator n u + cos r • (pole n).val

def normal (r : ℝ) (u : Ambient n) :=
  cos r • equator n u - sin r • (pole n).val

theorem point_deriv (r : ℝ) (u : Ambient n) :
    HasDerivAt (fun t ↦ point t u) (normal r u) r := by
  simpa only [point,normal,sub_eq_add_neg,neg_smul] using!
    ((Real.hasDerivAt_sin r).smul_const (equator n u)).fun_add
      ((Real.hasDerivAt_cos r).smul_const (pole n).val)

theorem point_unit (r : ℝ) (u : Directions n) : ‖point r u.val‖ = 1 := by
  have hh : ⟪equator n u.val,(pole n).val⟫ = 0 := by
    rw [real_inner_comm,orthogonal]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  simp [point,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,hh,sin_sq_add_cos_sq]

theorem normal_unit (r : ℝ) (u : Directions n) : ‖normal r u.val‖ = 1 := by
  have hh : ⟪equator n u.val,(pole n).val⟫ = 0 := by
    rw [real_inner_comm,orthogonal]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  simp [normal,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,hh,cos_sq_add_sin_sq]

theorem point_height (r : ℝ) (u : Ambient n) :
    ⟪(pole n).val,point r u⟫ = cos r := by
  simp [point,inner_add_right,real_inner_smul_right,orthogonal]

theorem point_orthogonal (r : ℝ) (u : Directions n) :
    ⟪point r u.val,normal r u.val⟫ = 0 := by
  have hh : ⟪equator n u.val,(pole n).val⟫ = 0 := by
    rw [real_inner_comm,orthogonal]
  simp [point,normal,inner_add_left,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,orthogonal,hh]
  ring

theorem support_slice (r : ℝ) (u : Directions n) :
    ⟪radial (point r u.val),normal r u.val⟫ = sin r := by
  rw [radial,inner_sub_left,real_inner_smul_left,point_orthogonal]
  simp [normal,inner_sub_right,real_inner_smul_right,orthogonal]

theorem point_smooth (r : ℝ) : ContDiff ℝ ∞ (point (n:=n) r) :=
  ((contDiff_const (c:=sin r)).smul (equator n).contDiff).add
    (contDiff_const (c:=cos r • (pole n).val))

theorem normal_smooth (r : ℝ) : ContDiff ℝ ∞ (normal (n:=n) r) :=
  ((contDiff_const (c:=cos r)).smul (equator n).contDiff).sub
    (contDiff_const (c:=sin r • (pole n).val))

theorem point_D (r : ℝ) (u v : Ambient n) :
    fderiv ℝ (point r) u v = sin r • equator n v := by
  have hh := (((equator n).toContinuousLinearMap.hasFDerivAt (x:=u)).fun_const_smul
    (sin r)).add_const (cos r • (pole n).val)
  exact congrArg (fun L : Ambient n →L[ℝ] Ambient (n+1) ↦ L v) hh.fderiv

theorem normal_D (r : ℝ) (u v : Ambient n) :
    fderiv ℝ (normal r) u v = cos r • equator n v := by
  have hh := (((equator n).toContinuousLinearMap.hasFDerivAt (x:=u)).fun_const_smul
    (cos r)).sub_const (sin r • (pole n).val)
  exact congrArg (fun L : Ambient n →L[ℝ] Ambient (n+1) ↦ L v) hh.fderiv

theorem slice_weingarten (hr : 0 < sin r) (u v : Ambient n) :
    fderiv ℝ (normal r) u v = (cos r / sin r) • fderiv ℝ (point r) u v := by
  rw [normal_D,point_D,smul_smul,div_mul_cancel₀ _ hr.ne']

theorem warping_pos (hr : 0 < r) (hr' : r < π / 2) : 0 < sin r ∧ 0 < cos r :=
  ⟨sin_pos_of_pos_of_lt_pi hr (by linarith),cos_pos_of_mem_Ioo ⟨by linarith,hr'⟩⟩

end RoundSphere

end ParabolicCurvature
