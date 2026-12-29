import ParabolicCurvature.CurvedLabels
import ParabolicCurvature.CurvedContinuation

/-! # The angular velocity of a radial graph

In polar coordinates the ambient metric is σ dr² + θ² g. If r
satisfies the scalar equation, the angular velocity is
−σ (∂r/∂t) ∇r / (θ² + σ |∇r|²). The denominator is positive
for spacelike graphs in de Sitter space. -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Polar

open InnerProductSpace

variable {m : CurvedLaw} {I : Set ℝ} {w : ℝ → Ambient n → ℝ}
    {R : RadialEquation F m} {x : Directions n} {v : ℝ}


structure Geometry (n : ℕ) (m : CurvedLaw) (a b : ℝ) where
  chart : ℝ × Ambient n → Ambient (n+1)
  θ : ℝ → ℝ
  metric : Ambient (n+1) → Ambient (n+1) → ℝ
  positive : ∀ r ∈ Icc a b, 0 < θ r
  smoothθ : ∀ r ∈ Icc a b, ContDiffAt ℝ ∞ θ r
  smooth : ∀ r ∈ Icc a b, ∀ x : Directions n, ContDiffAt ℝ ∞ chart (r,x.val)
  injective : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ x y : Directions n,
    chart (r,x.val) = chart (s,y.val) → x = y
  pull : ∀ r ∈ Icc a b, ∀ x : Directions n, ∀ c d : ℝ, ∀ h ∈ Tangent x, ∀ k ∈ Tangent x,
    metric (fderiv ℝ chart (r,x.val) (c,h)) (fderiv ℝ chart (r,x.val) (d,k)) =
      m.σ * c * d + θ r ^ 2 * ⟪h,k⟫

variable {Z : Geometry n m a b}

def grad (s : Ambient n → ℝ) (x : Ambient n) :=
  ⟪x,x⟫ • ((toDual ℝ (Ambient n)).symm (fderiv ℝ s x)) - fderiv ℝ s x x • x

theorem grad_normal (s : Ambient n → ℝ) (x : Ambient n) : ⟪x,grad s x⟫ = 0 := by
  rw [real_inner_comm,grad,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    toDual_symm_apply,mul_comm,sub_self]

theorem grad_tangent (s : Ambient n → ℝ) (x : Directions n) : grad s x.val ∈ Tangent x :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (grad_normal s x.val)

theorem grad_apply (s : Ambient n → ℝ) (x : Directions n) {k : Ambient n} (hk : k ∈ Tangent x) :
    ⟪grad s x.val,k⟫ = fderiv ℝ s x.val k := by
  rw [grad,inner_sub_left,real_inner_smul_left,real_inner_smul_left,toDual_symm_apply,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,one_mul,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp hk,mul_zero,sub_zero]

theorem smooth_grad (hs : ContDiffAt ℝ ∞ w.uncurry (t,x.val)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => grad (w p.1) p.2) (t,x.val) := by
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  have hd := smooth_dx hs
  exact ((contDiffAt_snd.inner ℝ contDiffAt_snd).smul (L.contDiff.contDiffAt.comp _ hd)).sub
    ((hd.clm_apply contDiffAt_snd).smul contDiffAt_snd)

def Geometry.denom (Z : Geometry n m a b) (s : Ambient n → ℝ) (x : Ambient n) :=
  Z.θ (s x) ^ 2 + m.σ * ⟪grad s x,grad s x⟫

/-- Identify the v in the scalar speed with the tilt of the radial graph. -/
def Geometry.Tilt (Z : Geometry n m a b) (R : RadialEquation F m) : Prop :=
  ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
    data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
      Z.denom s x.val = Z.θ (s x.val) ^ 2 * R.v (data s x.val) ^ 2

def Geometry.angular (Z : Geometry n m a b) (w : ℝ → Ambient n → ℝ)
    (t : ℝ) (x : Ambient n) :=
  (-(m.σ * dt w t x) / Z.denom (w t) x) • grad (w t) x

theorem smooth_denom (hs : ContDiffAt ℝ ∞ w.uncurry (t,x.val)) (hr : w t x.val ∈ Icc a b) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => Z.denom (w p.1) p.2) (t,x.val) := by
  have h := smooth_grad hs
  exact (((Z.smoothθ _ hr).comp (t,x.val) hs).pow 2).add (contDiffAt_const.mul (h.inner ℝ h))

theorem angular_tangent (Z : Geometry n m a b) (hs : SmoothAlong w I)
    (hr : ∀ t ∈ I, ∀ x : Directions n, w t x.val ∈ Icc a b)
    (hp : ∀ t ∈ I, ∀ x : Directions n, 0 < Z.denom (w t) x.val) :
    Tangential I (Z.angular w) := by
  refine ⟨fun t x => ?_,fun t ht x => ?_⟩
  · rw [Geometry.angular,real_inner_smul_right,grad_normal,mul_zero]
  have h := hs t ht x
  exact (((contDiffAt_const.mul (smooth_dt h)).neg.div (smooth_denom (Z:=Z) h (hr t ht x))
    (hp t ht x).ne').smul (smooth_grad h))

end Polar

end ParabolicCurvature.Analysis
