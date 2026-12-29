import ParabolicCurvature.PolarRecoveryRadial
import ParabolicCurvature.PolarSupportParameters
import ParabolicCurvature.PolarProjective

/-! # Continuous first and second jets for the polar substitution -/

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
open Short (Endomorphism projection)

variable {ℓ L : ℝ} {w d χ : ℝ → ℝ} {J : Set ℝ}
    {u : Ambient n → ℝ} {t : JetParameters m w n a b ℓ L} {κ : Fin n → ℝ}

/-- The dual first jet obtained from the support contact identity. -/
def contact (d : ℝ → ℝ) (t : JetParameters m w n a b ℓ L) : Jet (Ambient n) :=
  (t.dualDirection d,t.dualHeight d,
    (t.supportHeight d)⁻¹ • innerSL ℝ t.direction.val -
    t.dualHeight d • innerSL ℝ (t.dualDirection d))

theorem contact_continuous (W : Warping w d J) (hi : Icc a b ⊆ J) :
    Continuous (contact (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L) d) := by
  have hx : Continuous (fun t : JetParameters m w n a b ℓ L => t.direction.val) :=
    continuous_subtypeVal.comp JetParameters.continuous_direction
  have hy := JetParameters.continuous_dualDirection (m:=m) (n:=n) (ℓ:=ℓ) (L:=L) W hi
  have hs := JetParameters.continuous_dualHeight (m:=m) (n:=n) (ℓ:=ℓ) (L:=L) W hi
  have hh := JetParameters.continuous_supportHeight (m:=m) (n:=n) (ℓ:=ℓ) (L:=L) W hi
  have hd := (toDual ℝ (Ambient n)).continuous
  exact hy.prodMk (hs.prodMk (((hh.inv₀ (fun t => (t.supportHeight_pos W hi).ne')).smul
    (hd.comp hx)).sub (hs.smul (hd.comp hy))))

theorem contact_position (W : Warping w d J) (hi : Icc a b ⊆ J)
    (t : JetParameters m w n a b ℓ L) :
    position (contact d t) = (t.supportHeight d)⁻¹ • t.direction.val := by
  apply ext_inner_left ℝ
  intro v
  simp only [position,contact,angle,t.dualDirection_unit W hi,inv_one,one_smul,
    inner_add_right,real_inner_smul_right,Newton.raise_inner,sub_apply,smul_apply,
    smul_eq_mul,innerSL_apply_apply]
  rw [real_inner_comm v (t.dualDirection d),real_inner_comm v t.direction.val]
  ring

theorem contact_direction (W : Warping w d J) (hi : Icc a b ⊆ J)
    (t : JetParameters m w n a b ℓ L) :
    direction (contact d t) = t.direction.val := by
  rw [direction,contact_position W hi,angle_smul t.direction (inv_pos.mpr
    (t.supportHeight_pos W hi))]
  exact (show ‖t.dualDirection d‖ • t.direction.val = _ by
    rw [t.dualDirection_unit W hi,one_smul])

theorem contact_norm (W : Warping w d J) (hi : Icc a b ⊆ J)
    (t : JetParameters m w n a b ℓ L) :
    ‖position (contact d t)‖⁻¹ = ratio w d t.height := by
  rw [contact_position W hi,norm_smul,unit_norm,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (t.supportHeight_pos W hi)),mul_one,inv_inv]
  rfl

/-- The projective matrix of radii on the tangent space. -/
def radii (d : ℝ → ℝ) (z : JetParameters m w n a b ℓ L × (Fin n → ℝ)) :
    Endomorphism n :=
  (z.1.angle / w z.1.height ^ 2) •
    secondMap m.σ (w z.1.height) (d z.1.height) z.1.angle z.1.height
      z.1.gradient (JetParameters.primal d z).1.2.2

/-- The differential of the original radial projection is the inverse
differential needed to recover the derivatives of the radial function. -/
def push (d : ℝ → ℝ) (z : JetParameters m w n a b ℓ L × (Fin n → ℝ)) :
    Endomorphism n :=
  (innerSL ℝ z.1.direction.val).smulRight (z.1.dualDirection d) +
  z.1.dualHeight d • (projection (z.1.dualDirection d)).comp
    ((radii d z).comp (projection z.1.direction.val))

theorem radii_continuous (W : Warping w d J) (hi : Icc a b ⊆ J) (hℓ : 0 < ℓ) :
    Continuous (radii (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L) d) := by
  let P := JetParameters m w n a b ℓ L × (Fin n → ℝ)
  have hc : Continuous (fun z : P => z.1.height) :=
    JetParameters.continuous_height.comp continuous_fst
  have hp : Continuous (fun z : P => z.1.gradient) :=
    (JetParameters.continuous_gradient W hi).comp continuous_fst
  have hv : Continuous (fun z : P => z.1.angle) :=
    JetParameters.continuous_angle.comp continuous_fst
  have ha : Continuous (fun z : P => (JetParameters.primal d z).1.2.2) :=
    (JetParameters.continuous_primal W hi hℓ).fst.snd.snd
  have hw : Continuous (fun z : P => w z.1.height) :=
    continuous_iff_continuousAt.mpr fun z =>
      (W.smooth _ (hi z.1.height_mem)).1.continuousAt.comp_of_eq hc.continuousAt rfl
  have hd : Continuous (fun z : P => d z.1.height) :=
    continuous_iff_continuousAt.mpr fun z =>
      (W.smooth _ (hi z.1.height_mem)).2.continuousAt.comp_of_eq hc.continuousAt rfl
  have h₀ (z : P) := (W.pos _ (hi z.1.height_mem)).1.ne'
  have hv' (z : P) := (z.1.angle_pos hℓ).ne'
  let A := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Ambient n) (Ambient n)
  have hr := (A.continuous.comp ((toDual ℝ (Ambient n)).continuous.comp hp)).clm_apply hp
  refine (hv.div (hw.pow 2) (fun z => pow_ne_zero 2 (h₀ z))).smul ((hv.inv₀ hv').smul ?_)
  have hid := continuous_const (X:=P) (y:=ContinuousLinearMap.id ℝ (Ambient n))
  exact (((hw.mul hd).smul hid).add
    ((((continuous_const (y:=2*m.σ)).mul hd).div hw h₀).smul hr)).sub
      ((continuous_const (y:=m.σ)).smul (ha.sub (hc.smul hid)))

theorem push_continuous (W : Warping w d J) (hi : Icc a b ⊆ J) (hℓ : 0 < ℓ) :
    Continuous (push (m:=m) (w:=w) (n:=n) (a:=a) (b:=b) (ℓ:=ℓ) (L:=L) d) := by
  let P := JetParameters m w n a b ℓ L × (Fin n → ℝ)
  have hx : Continuous (fun z : P => z.1.direction.val) :=
    continuous_subtypeVal.comp (JetParameters.continuous_direction.comp continuous_fst)
  have hy : Continuous (fun z : P => z.1.dualDirection d) :=
    (JetParameters.continuous_dualDirection W hi).comp continuous_fst
  have hs : Continuous (fun z : P => z.1.dualHeight d) :=
    (JetParameters.continuous_dualHeight W hi).comp continuous_fst
  let A := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Ambient n) (Ambient n)
  have hr := (A.continuous.comp ((toDual ℝ (Ambient n)).continuous.comp hx)).clm_apply hy
  have hpr := (projection_cd n).continuous
  exact hr.add (hs.smul ((hpr.comp hy).clm_comp
    ((radii_continuous W hi hℓ).clm_comp (hpr.comp hx))))

end Recovery

end ParabolicCurvature.Analysis.Polar
