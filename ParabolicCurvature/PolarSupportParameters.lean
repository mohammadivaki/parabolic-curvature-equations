import ParabolicCurvature.PolarNormal

/-! # Projective support coordinates on the compact parameter space -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar.JetParameters

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b ℓ L : ℝ} {w d : ℝ → ℝ} {J : Set ℝ} {m : CurvedLaw}

def supportHeight (d : ℝ → ℝ) (u : JetParameters m w n a b ℓ L) :=
  d u.height / w u.height

def supportGradient (u : JetParameters m w n a b ℓ L) :=
  (-m.σ / w u.height ^ 2) • u.gradient

def supportPosition (d : ℝ → ℝ) (u : JetParameters m w n a b ℓ L) :=
  u.supportHeight d • u.direction.val + u.supportGradient

def dualHeight (d : ℝ → ℝ) (u : JetParameters m w n a b ℓ L) :=
  ‖u.supportPosition d‖⁻¹

def dualDirection (d : ℝ → ℝ) (u : JetParameters m w n a b ℓ L) :=
  u.dualHeight d • u.supportPosition d

variable (u : JetParameters m w n a b ℓ L)

theorem supportHeight_pos (W : Warping w d J) (hJ : Icc a b ⊆ J) : 0 < u.supportHeight d :=
  div_pos (W.pos _ (hJ u.height_mem)).2 (W.pos _ (hJ u.height_mem)).1

theorem supportPosition_inner (d : ℝ → ℝ) :
    ⟪u.direction.val,u.supportPosition d⟫ = u.supportHeight d := by
  rw [supportPosition,supportGradient,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.gradient_mem,
    real_inner_self_eq_norm_sq,unit_norm]
  ring

theorem supportPosition_ne (W : Warping w d J) (hJ : Icc a b ⊆ J) :
    u.supportPosition d ≠ 0 := by
  intro h
  have he := u.supportPosition_inner d
  rw [h,inner_zero_right] at he
  exact (u.supportHeight_pos W hJ).ne he

theorem dualHeight_pos (W : Warping w d J) (hJ : Icc a b ⊆ J) : 0 < u.dualHeight d :=
  inv_pos.mpr (norm_pos_iff.mpr (u.supportPosition_ne W hJ))

theorem dualDirection_inner (d : ℝ → ℝ) :
    ⟪u.direction.val,u.dualDirection d⟫ = u.dualHeight d * u.supportHeight d := by
  rw [dualDirection,real_inner_smul_right,supportPosition_inner]

theorem dualDirection_pos (W : Warping w d J) (hJ : Icc a b ⊆ J) :
    0 < ⟪u.direction.val,u.dualDirection d⟫ := by
  rw [dualDirection_inner]
  exact mul_pos (u.dualHeight_pos W hJ) (u.supportHeight_pos W hJ)

theorem dualDirection_unit (W : Warping w d J) (hJ : Icc a b ⊆ J) :
    ‖u.dualDirection d‖ = 1 := by
  rw [dualDirection,norm_smul,Real.norm_eq_abs,abs_of_pos (u.dualHeight_pos W hJ),dualHeight,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (u.supportPosition_ne W hJ))]

def dualPoint (W : Warping w d J) (hJ : Icc a b ⊆ J) : Directions n :=
  ⟨u.dualDirection d,mem_sphere_zero_iff_norm.mpr (u.dualDirection_unit W hJ)⟩

theorem continuous_supportHeight (W : Warping w d J) (hJ : Icc a b ⊆ J) :
    Continuous (supportHeight (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L) d) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨hw,hd⟩ := W.smooth _ (hJ t.height_mem)
  exact (hd.continuousAt.comp continuous_height.continuousAt).div
    (hw.continuousAt.comp continuous_height.continuousAt) (W.pos _ (hJ t.height_mem)).1.ne'

theorem continuous_supportGradient (W : Warping w d J) (hJ : Icc a b ⊆ J) :
    Continuous (supportGradient (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L)) := by
  have hw : Continuous (fun t : JetParameters m w n a b ℓ L => w t.height) :=
    continuous_iff_continuousAt.mpr fun t =>
      (W.smooth _ (hJ t.height_mem)).1.continuousAt.comp continuous_height.continuousAt
  exact ((continuous_const (y:=-m.σ)).div (hw.pow 2)
    (fun t => pow_ne_zero _ (W.pos _ (hJ t.height_mem)).1.ne')).smul (continuous_gradient W hJ)

theorem continuous_supportPosition (W : Warping w d J) (hJ : Icc a b ⊆ J) :
    Continuous (supportPosition (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L) d) :=
  ((continuous_supportHeight W hJ).smul (continuous_subtypeVal.comp continuous_direction)).add
    (continuous_supportGradient W hJ)

theorem continuous_dualHeight (W : Warping w d J) (hJ : Icc a b ⊆ J) :
    Continuous (dualHeight (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L) d) :=
  (continuous_supportPosition W hJ).norm.inv₀
    (fun t => norm_ne_zero_iff.mpr (t.supportPosition_ne W hJ))

theorem continuous_dualDirection (W : Warping w d J) (hJ : Icc a b ⊆ J) :
    Continuous (dualDirection (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L) d) :=
  (continuous_dualHeight W hJ).smul (continuous_supportPosition W hJ)

theorem dualDirection_normal {Z : Geometry n m a b}
    (t : JetParameters m Z.θ n a b ℓ L)
    (hd : d t.height = deriv Z.θ t.height) :
    t.dualDirection d = normalDirection Z t := by
  have hw := Z.positive _ t.height_mem
  have he : t.supportPosition d = (Z.θ t.height)⁻¹ • angularNormal Z t := by
    rw [supportPosition,supportHeight,hd,supportGradient,gradient,angularNormal,smul_smul,
      smul_sub,smul_smul,smul_smul,sub_eq_add_neg,← neg_smul]
    congr 2 <;> field_simp
  rw [dualDirection,dualHeight,he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hw),
    smul_smul,mul_inv,inv_inv,mul_comm (Z.θ t.height),mul_assoc,mul_inv_cancel₀ hw.ne',mul_one]
  rfl

end ParabolicCurvature.Analysis.Polar.JetParameters
