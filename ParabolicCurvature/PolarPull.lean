import ParabolicCurvature.PolarProjective
import ParabolicCurvature.PolarDualInverse

/-! # The radial first jet in projective support coordinates -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b ℓ L : ℝ} {w d χ : ℝ → ℝ} {J : Set ℝ} {m : CurvedLaw}
    {z : Point n}

def Y (z : Point n) : Ambient n := z.1.2.1 • unitNormal z + tangential z

def pull (m : CurvedLaw) (w χ : ℝ → ℝ) (z : Point n) : Point n :=
  let x := ‖Y z‖⁻¹ • Y z
  let h := ‖Y z‖⁻¹
  let r := χ h
  let p := (-m.σ * w r ^ 2) • (z.1.2.1⁻¹ • unitNormal z - h • x)
  ((x,r,0),p)

def pullBase (m : CurvedLaw) (w d χ : ℝ → ℝ) (J : Set ℝ) (n : ℕ) : Set (Point n) :=
  {z | z.1.1 ≠ 0 ∧ 0 < z.1.2.1 ∧ Y z ≠ 0 ∧ ‖Y z‖⁻¹ ∈ ratio w d '' J ∧ pull m w χ z ∈ base m w J n}

theorem normal_smooth (hz : z.1.1 ≠ 0) : ContDiffAt ℝ ∞ unitNormal z :=
  (angle_smooth hz).comp (f:=fun y : Point n => y.1.1) z contDiffAt_fst.fst

theorem Y_smooth (hz : z.1.1 ≠ 0) : ContDiffAt ℝ ∞ Y z :=
  (contDiffAt_fst.snd.fst.smul (normal_smooth hz)).add tangent_smooth.contDiffAt

theorem Y_inner (z : Point n) : ⟪Y z,z.1.1⟫ = z.1.2.1 * ‖z.1.1‖ := by
  rw [real_inner_comm,Y,inner_add_right,real_inner_smul_right,tangential_orthogonal,
    add_zero,unitNormal,real_inner_smul_right,real_inner_self_eq_norm_sq]
  by_cases h : ‖z.1.1‖ = 0
  · simp [h]
  field_simp

theorem pull_unit (hz : z ∈ pullBase m w d χ J n) : ‖(pull m w χ z).1.1‖ = 1 := by
  change ‖‖Y z‖⁻¹ • Y z‖ = 1
  have hp := norm_pos_iff.mpr hz.2.2.1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

theorem pull_inner_pos (hz : z ∈ pullBase m w d χ J n) :
    0 < ⟪(pull m w χ z).1.1,z.1.1⟫ := by
  change 0 < ⟪‖Y z‖⁻¹ • Y z,z.1.1⟫
  rw [real_inner_smul_left,Y_inner]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hz.2.2.1))
    (mul_pos hz.2.1 (norm_pos_iff.mpr hz.1))


theorem pull_ratio (hχ : ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r))
    (hz : z ∈ pullBase m w d χ J n) : ratio w d (pull m w χ z).1.2.1 = ‖Y z‖⁻¹ := by
  obtain ⟨r,hr,he⟩ := hz.2.2.2.1
  change ratio w d (χ ‖Y z‖⁻¹) = _
  rw [← he,(hχ r hr).1]

theorem pull_Y (hz : z ∈ pullBase m w d χ J n) :
    ‖Y z‖ • (pull m w χ z).1.1 = Y z :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr hz.2.2.1) _

theorem pull_inner (hz : z ∈ pullBase m w d χ J n) :
    ⟪(pull m w χ z).1.1,unitNormal z⟫ = ‖Y z‖⁻¹ * z.1.2.1 := by
  change ⟪‖Y z‖⁻¹ • Y z,unitNormal z⟫ = _
  rw [real_inner_smul_left,unitNormal,real_inner_smul_right,Y_inner]
  have hn := norm_pos_iff.mpr hz.1
  field_simp

theorem pull_tangent (hz : z ∈ pullBase m w d χ J n) :
    ⟪(pull m w χ z).1.1,(pull m w χ z).2⟫ = 0 := by
  let x := (pull m w χ z).1.1
  have hxy : ⟪x,unitNormal z⟫ = ‖Y z‖⁻¹ * z.1.2.1 := pull_inner hz
  change ⟪x,(-m.σ * w _ ^ 2) • (z.1.2.1⁻¹ • unitNormal z - ‖Y z‖⁻¹ • x)⟫ = 0
  rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    hxy,real_inner_self_eq_norm_sq,show ‖x‖ = 1 from pull_unit hz,one_pow,mul_one,
    mul_comm ‖Y z‖⁻¹ z.1.2.1,inv_mul_cancel_left₀ hz.2.1.ne',sub_self,mul_zero]

theorem pull_tangential (hz : z ∈ pullBase m w d χ J n) :
    tangential (pull m w χ z) = (pull m w χ z).2 :=
  tangential_eq (pull_unit hz) (pull_tangent hz)

theorem pull_smooth (W : Warping w d J)
    (hχ : ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r))
    (hz : z ∈ pullBase m w d χ J n) : ContDiffAt ℝ ∞ (pull m w χ) z := by
  have hY := Y_smooth hz.1
  have hh : ContDiffAt ℝ ∞ (fun t => ‖Y t‖⁻¹) z :=
    ((contDiffAt_norm ℝ hz.2.2.1).comp z hY).inv (norm_ne_zero_iff.mpr hz.2.2.1)
  have hx := hh.smul hY
  have hi : ContDiffAt ℝ ∞ χ ‖Y z‖⁻¹ := by
    obtain ⟨r,hr,he⟩ := hz.2.2.2.1
    rw [← he]
    exact (hχ r hr).2
  have hr := hi.comp (f:=fun t => ‖Y t‖⁻¹) z hh
  have hw := (W.smooth _ hz.2.2.2.2.2.1).1.comp (f:=fun t => χ ‖Y t‖⁻¹) z hr
  have hs : ContDiffAt ℝ ∞ (fun t : Point n => t.1.2.1⁻¹) z :=
    contDiffAt_fst.snd.fst.inv hz.2.1.ne'
  exact (hx.prodMk (hr.prodMk contDiffAt_const)).prodMk
    ((contDiffAt_const.mul (hw.pow 2)).smul
      ((hs.smul (normal_smooth hz.1)).sub (hh.smul hx)))

theorem pullBase_open (W : Warping w d J)
    (hχ : ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r))
    (hOpen : IsOpen (ratio w d '' J)) : IsOpen (pullBase m w d χ J n) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  have h₁ := (show Continuous (fun t : Point n => t.1.1) by fun_prop).continuousAt
    (isOpen_ne.mem_nhds hz.1)
  have h₂ := (show Continuous (fun t : Point n => t.1.2.1) by fun_prop).continuousAt
    (lt_mem_nhds hz.2.1)
  have hY := (Y_smooth hz.1).continuousAt
  have h₃ := hY (isOpen_ne.mem_nhds hz.2.2.1)
  have h₄ := (hY.norm.inv₀ (norm_ne_zero_iff.mpr hz.2.2.1)) (hOpen.mem_nhds hz.2.2.2.1)
  have hp := (pull_smooth W hχ hz).continuousAt
  have hB := hz.2.2.2.2
  have h₅ := hp.fst.fst (isOpen_ne.mem_nhds hB.1)
  have h₆ := hp.fst.snd.fst (W.isOpen.mem_nhds hB.2.1)
  have h₇ := ((den_smooth W (m:=m) hB.2.1).continuousAt.comp hp) (lt_mem_nhds hB.2.2)
  exact inter_mem (mem_map.mp h₁) (inter_mem (mem_map.mp h₂) (inter_mem (mem_map.mp h₃)
    (inter_mem (mem_map.mp h₄) (inter_mem (mem_map.mp h₅)
      (inter_mem (mem_map.mp h₆) (mem_map.mp h₇))))))

namespace JetParameters

variable (u : JetParameters m w n a b ℓ L)

theorem unitNormal_dual (W : Warping w d J) (hJ : Icc a b ⊆ J) (κ : Fin n → ℝ) :
    unitNormal (dual d (u,κ)) = u.dualDirection d := by
  change ‖u.dualDirection d‖⁻¹ • u.dualDirection d = _
  rw [u.dualDirection_unit W hJ,inv_one,one_smul]

theorem Y_dual (W : Warping w d J) (hJ : Icc a b ⊆ J) (κ : Fin n → ℝ) :
    Y (dual d (u,κ)) = (u.supportHeight d)⁻¹ • u.direction.val := by
  rw [Y,u.unitNormal_dual W hJ,tangential_eq (z:=dual d (u,κ)) (u.dualDirection_unit W hJ)
    (u.dual_gradient_tangent W hJ κ)]
  exact u.dual_position d κ

theorem h_dual (W : Warping w d J) (hJ : Icc a b ⊆ J) (κ : Fin n → ℝ) :
    ‖Y (dual d (u,κ))‖⁻¹ = u.supportHeight d := by
  rw [u.Y_dual W hJ,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (u.supportHeight_pos W hJ)),
    unit_norm,mul_one,inv_inv]

theorem pull_dual (W : Warping w d J) (hJ : Icc a b ⊆ J)
    (hχ : ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r)) (κ : Fin n → ℝ) :
    pull m w χ (dual d (u,κ)) = ((u.direction.val,u.height,0),u.gradient) := by
  have hr : χ (u.supportHeight d) = u.height := (hχ _ (hJ u.height_mem)).1
  simp only [pull,u.h_dual W hJ,hr,u.unitNormal_dual W hJ]
  simp only [u.Y_dual W hJ,smul_inv_smul₀ (u.supportHeight_pos W hJ).ne',
    show (dual d (u,κ)).1.2.1 = u.dualHeight d from rfl,u.dual_gradient_eq W hJ]

theorem dual_pullBase (W : Warping w d J) (hJ : Icc a b ⊆ J)
    (hχ : ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r))
    (hℓ : 0 < ℓ) (κ : Fin n → ℝ) : dual d (u,κ) ∈ pullBase m w d χ J n := by
  have hy : u.dualDirection d ≠ 0 :=
    norm_ne_zero_iff.mp ((u.dualDirection_unit W hJ).trans_ne one_ne_zero)
  have hx : u.direction.val ≠ 0 :=
    norm_ne_zero_iff.mp ((unit_norm u.direction).trans_ne one_ne_zero)
  refine ⟨hy,u.dualHeight_pos W hJ,?_,⟨u.height,hJ u.height_mem,(u.h_dual W hJ κ).symm⟩,?_⟩
  · rw [u.Y_dual W hJ]
    exact smul_ne_zero (inv_pos.mpr (u.supportHeight_pos W hJ)).ne' hx
  · rw [u.pull_dual W hJ hχ]
    refine ⟨hx,hJ u.height_mem,?_⟩
    change 0 < den m w (primal d (u,κ))
    rw [u.primal_den]
    exact mul_pos (pow_pos (W.pos _ (hJ u.height_mem)).1 _) (pow_pos (u.angle_pos hℓ) _)

theorem pull_dual_tilt (W : Warping w d J) (hJ : Icc a b ⊆ J)
    (hχ : ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r))
    (hℓ : 0 < ℓ) (κ : Fin n → ℝ) :
    tilt m w (pull m w χ (dual d (u,κ))) = u.angle := by
  rw [u.pull_dual W hJ hχ]
  exact u.primal_tilt (d:=d) κ (W.pos _ (hJ u.height_mem)).1 (u.angle_pos hℓ)

end JetParameters

end ParabolicCurvature.Analysis.Polar
