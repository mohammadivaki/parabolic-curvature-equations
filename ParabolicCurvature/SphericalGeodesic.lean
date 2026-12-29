import ParabolicCurvature.SphericalAnnulus

/-! # The shape operator of a round barrier -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Real

namespace ParabolicCurvature

variable {n : ℕ} {a b c q r : ℝ}

namespace RoundSphere

def geodesicSphere (n : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < π / 2) :
    SphericalSurface n where
  X := point r
  ν := normal r
  κ := fun _ _ ↦ cos r / sin r
  regular := fun _ ↦ (point_smooth _).contDiffAt
  smoothNormal := fun _ ↦ (normal_smooth _).contDiffAt
  embedded := by
    intro x _ y _ hxy
    exact (equator n).injective (smul_right_injective _ (warping_pos hr hr').1.ne'
      (add_right_cancel hxy))
  sphere := point_unit _
  northern := fun u ↦ by
    rw [← height, point_height]
    exact (warping_pos hr hr').2
  unit := normal_unit _
  tangent := point_orthogonal _
  normal := by
    intro u v
    have hv : ⟪u.val,v.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop
    rw [point_D,normal,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
      (equator n).inner_map_map,hv,real_inner_smul_left,real_inner_smul_right,orthogonal]
    ring
  orientation := fun u ↦ (warping_pos hr hr').1.trans_eq (support_slice _ u).symm
  strictlyConvex := fun _ _ ↦ div_pos (warping_pos hr hr').2 (warping_pos hr hr').1
  principal := by
    intro u
    let d (i : Fin n) : Tangent u := (sin r)⁻¹ • frame u i
    refine ⟨d, ?_,fun i ↦ slice_weingarten (warping_pos hr hr').1 _ _⟩
    have he (i : Fin n) : fderiv ℝ (point r) u.val (d i).val = equator n (frame u i).val := by
      rw [point_D]
      change sin r • equator n ((sin r)⁻¹ • (frame u i).val) = _
      rw [map_smul,smul_inv_smul₀ (warping_pos hr hr').1.ne']
    rw [orthonormal_iff_ite]
    intro i j
    rw [he,he,(equator n).inner_map_map]
    exact (frame u).inner_eq_ite i j

theorem geodesicSphere_mem_annulus (n : ℕ) (ha : 0 < a) (hb : b < π / 2)
    (hr : r ∈ Icc a b) (u : Directions n) :
    (geodesicSphere n (ha.trans_le hr.1) (hr.2.trans_lt hb)).X u.val ∈ annulus n a b :=
  point_mem_annulus ha.le (by linarith [Real.pi_pos]) hr u

theorem geodesicSphere_support (n : ℕ) (hr : 0 < r) (hr' : r < π / 2)
    (u : Directions n) : (geodesicSphere n hr hr').s u = sin r :=
  support_slice _ _

theorem geodesicSphere_curvature {F : (Fin n → ℝ) → ℝ} (h : Assumption31i F)
    (hr : 0 < r) (hr' : r < π / 2) (u : Directions n) :
    F ((geodesicSphere n hr hr').κ u) = n * cos r / sin r := by
  have hp := warping_pos hr hr'
  have he := h.homogeneous (fun _ ↦ 1) (fun _ ↦ one_pos) _ (div_pos hp.2 hp.1)
  rw [h.normalized] at he
  simpa only [Pi.smul_def,smul_eq_mul,mul_one,one_mul,mul_comm (cos r / sin r),
    mul_div_assoc,geodesicSphere] using! he

end RoundSphere

end ParabolicCurvature
