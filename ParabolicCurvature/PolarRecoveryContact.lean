import ParabolicCurvature.PolarRecoveryParameters
import ParabolicCurvature.PolarRecoveryInverse
import ParabolicCurvature.DualSupportAngular

/-! # The angular derivative and the first jet at a contact pair -/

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

open DualSupport

theorem support_data (W : Projective m w d J) (hs : Newton.Smooth u)
    (hr : u x.val ∈ J) (ht : JetParameters.primal d (t,κ) = data u x.val) :
    t.supportPosition d = inverseGauss (ratio w d ∘ u) x.val := by
  have hx : t.direction.val = x.val := congrArg (fun z : Point n => z.1.1) ht
  have he : t.height = u x.val := congrArg (fun z : Point n => z.1.2.1) ht
  have hg : t.gradient = (data u x.val).2 := congrArg Prod.snd ht
  have hm := ratio_gradient W hs hr
  rw [Quadric.gradient_of_data,grad,real_inner_self_eq_norm_sq,unit_norm,one_pow,one_smul] at hm
  rw [JetParameters.supportPosition,JetParameters.supportHeight,JetParameters.supportGradient,
    hx,he,hg,← hm,inverseGauss]
  rfl

theorem dual_data (W : Projective m w d J) (hs : Newton.Smooth u)
    (H : Strict (ratio w d ∘ u)) (hr : u x.val ∈ J)
    (ht : JetParameters.primal d (t,κ) = data u x.val) :
    t.dualDirection d = (ray (ratio w d ∘ u) x).val ∧
    t.dualHeight d = dual (ratio w d ∘ u) (ray (ratio w d ∘ u) x).val := by
  have he := support_data W hs hr ht
  rw [JetParameters.dualDirection,JetParameters.dualHeight,he,H.value,H.angle]
  exact ⟨rfl,rfl⟩

theorem contact_data (W : Projective m w d J) (hs : Newton.Smooth u)
    (H : Strict (ratio w d ∘ u)) (hr : u x.val ∈ J)
    (ht : JetParameters.primal d (t,κ) = data u x.val) :
    contact d t = input (dual (ratio w d ∘ u)) (ray (ratio w d ∘ u) x).val := by
  have hx : t.direction.val = x.val := congrArg (fun z : Point n => z.1.1) ht
  have he : t.supportHeight d = (ratio w d ∘ u) x.val :=
    congrArg (ratio w d) (show t.height = u x.val from
      congrArg (fun z : Point n => z.1.2.1) ht)
  obtain ⟨hy,hv⟩ := dual_data W hs H hr ht
  rw [contact,hx,he,hy,hv,input]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ext v
  simp only [sub_apply,smul_apply,innerSL_apply_apply,smul_eq_mul,H.derivative]

theorem radii_data (W : Projective m w d J) (hℓ : 0 < ℓ) (hs : Newton.Smooth u)
    (hr : u x.val ∈ J) (ht : JetParameters.primal d (t,κ) = data u x.val)
    {v : Ambient n} (hv : v ∈ Tangent x) :
    radii d (t,κ) v = (Short.state (ratio w d ∘ u) x.val).2.2 v := by
  have he : t.height = u x.val := congrArg (fun z : Point n => z.1.2.1) ht
  have hg : t.gradient = (data u x.val).2 := congrArg Prod.snd ht
  simp only [radii,smul_apply,he,hg,ht]
  exact (secondMap_state (ratio_form W hs hr (t.angle_pos hℓ)) hv).symm

theorem push_data (W : Projective m w d J) (hℓ : 0 < ℓ) (hs : Newton.Smooth u)
    (H : Strict (ratio w d ∘ u)) (hr : u x.val ∈ J)
    (ht : JetParameters.primal d (t,κ) = data u x.val) :
    push d (t,κ) = fderiv ℝ (DualSupport.angular (ratio w d ∘ u)) x.val := by
  have hx : t.direction.val = x.val := congrArg (fun z : Point n => z.1.1) ht
  obtain ⟨hy,hv⟩ := dual_data W hs H hr ht
  ext1 v
  simp only [push,add_apply,smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    ContinuousLinearMap.smulRight_apply,hy,hv,hx,H.derivative_angular,
    radii_data W hℓ hs hr ht (projection_mem x v)]

end Recovery

end ParabolicCurvature.Analysis.Polar
