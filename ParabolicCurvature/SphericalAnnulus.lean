import ParabolicCurvature.SphericalSlice

/-! # Polar coordinates on a spherical annulus -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Real

namespace ParabolicCurvature

variable {n : ℕ} {a b c q r : ℝ}

namespace RoundSphere


theorem radial_eq (r : ℝ) (u : Ambient n) :
    radial (point r u) = sin r • normal r u := by
  rw [radial,point_height,point,normal,smul_add,smul_sub,smul_smul,smul_smul,
    smul_smul,smul_smul,mul_comm (cos r) (sin r),add_sub_assoc]
  have he : cos r * cos r = 1 - sin r * sin r := by
    nlinarith only [sin_sq_add_cos_sq r]
  rw [he,sub_smul,one_smul,sub_right_comm,sub_self,zero_sub,sub_eq_add_neg]

theorem point_radius (hr : 0 ≤ r) (hr' : r ≤ π) (u : Ambient n) :
    arccos ⟪(pole n).val,point r u⟫ = r := by
  rw [point_height,arccos_cos hr hr']

theorem point_mem_annulus (ha : 0 ≤ a) (hb : b ≤ π) (hr : r ∈ Icc a b) (u : Directions n) :
    point r u.val ∈ annulus n a b := by
  refine ⟨point_unit _ _,?_⟩
  rw [point_height]
  exact ⟨cos_le_cos_of_nonneg_of_le_pi (ha.trans hr.1) hb hr.2,
    cos_le_cos_of_nonneg_of_le_pi ha (hr.2.trans hb) hr.1⟩

theorem exists_direction {x : Ambient (n+1)} (hx : ‖x‖ = 1)
    (hr : 0 < sin r) (he : ⟪(pole n).val,x⟫ = cos r) :
    ∃ u : Directions n, x = point r u.val := by
  let v := x - cos r • (pole n).val
  have hn : ‖v‖ = sin r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr.le]
    have hi : ⟪x,(pole n).val⟫ = cos r := by rw [real_inner_comm,he]
    simp [v,norm_sub_sq_real,hx,real_inner_smul_right,hi,norm_smul]
    nlinarith only [sin_sq_add_cos_sq r]
  have hv : v ∈ Tangent (pole n) := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    simp [v,inner_sub_right,real_inner_smul_right,he]
  let w : Tangent (pole n) := ⟨v,hv⟩
  let u := (frame (pole n)).repr ((sin r)⁻¹ • w)
  have hu : ‖u‖ = 1 := by
    have hh : ‖w‖ = sin r := hn
    simp [u,norm_smul,hh,abs_of_pos hr,hr.ne']
  refine ⟨⟨u,by simpa using hu⟩,?_⟩
  have heq : equator n u = (sin r)⁻¹ • v := by
    change ((frame (pole n)).repr.symm ((frame (pole n)).repr ((sin r)⁻¹ • w))).val = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  change x = point r u
  rw [point,heq,smul_inv_smul₀ hr.ne',show v = _ from rfl,sub_add_cancel]

theorem mem_annulus_iff {x : Ambient (n+1)} (ha : 0 < a) (hab : a < b) (hb : b < π / 2) :
    x ∈ annulus n a b ↔ ∃ r ∈ Icc a b, ∃ u : Directions n, x = point r u.val := by
  have hb' : b ≤ π := by linarith
  constructor
  · rintro ⟨hx,h₁,h₂⟩
    let r := arccos ⟪(pole n).val,x⟫
    have hr : r ∈ Icc a b := by
      have hh := arccos_le_arccos h₂
      have hh' := arccos_le_arccos h₁
      rw [arccos_cos ha.le (hab.le.trans hb')] at hh
      rw [arccos_cos (ha.trans hab).le hb'] at hh'
      exact ⟨hh,hh'⟩
    exact ⟨r,hr,exists_direction hx (warping_pos (ha.trans_le hr.1) (hr.2.trans_lt hb)).1
      (cos_arccos ((neg_one_le_cos b).trans h₁) (h₂.trans (cos_le_one a))).symm⟩
  rintro ⟨r,hr,u,rfl⟩
  exact point_mem_annulus ha.le hb' hr u

end RoundSphere

end ParabolicCurvature
