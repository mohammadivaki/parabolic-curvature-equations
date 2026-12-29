import ParabolicCurvature.CurvedForms
import ParabolicCurvature.CurvedBarriers

/-! # The angular parametrization of the limiting spherical graph -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis
open Polar ParabolicCurvature.Evolution RoundSphere Real

variable {n : ℕ} {a b q : ℝ} {F : (Fin n → ℝ) → ℝ}
    {s : Ambient n → ℝ} {R : RadialEquation F .riemannian}
    {f : SphericalDatum n} {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


namespace SphereGraph

variable {ha : 0 < a} {hb : b < π / 2}

theorem regular (hp : SphericalData F f a b) (H : R.Solution a b s)
    (x : Directions n) : (spherical n hp.inner hp.outer).At s x := by
  refine ⟨H.height x,H.smooth x,?_⟩
  have hh := (spherical n hp.inner hp.outer).positive _ (H.height x)
  rw [Geometry.denom,CurvedLaw.σ,one_mul]
  exact add_pos_of_pos_of_nonneg (pow_pos hh _) real_inner_self_nonneg

theorem regularNormal (h : (spherical n ha hb).At s x) :
    ContDiffAt ℝ ∞ ((spherical n ha hb).normal s) x.val := by
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => s p.2) (0,x.val) :=
    h.smooth.comp (0,x.val) contDiffAt_snd
  exact (h.smooth_normal (w:=fun _ => s) (t:=0) hs).comp (f:=fun y => (0,y))
    x.val (contDiffAt_const.prodMk contDiffAt_id)

theorem unit (h : (spherical n ha hb).At s x) :
    ‖(spherical n ha hb).normal s x.val‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  simpa only [spherical,warped,quad,sub_self,zero_mul,add_zero,CurvedLaw.σ,
    real_inner_self_eq_norm_sq,one_pow] using h.unit


/-- The angular coordinates used in the scalar operator. These formulas
apply to all admissible graphs independently of any evolution equation. -/
structure Coordinates (R : RadialEquation F .riemannian)
    (hp : SphericalData F f a b) : Prop where
  critical : R.SphereGeometry f a b
  tilt : (spherical n hp.inner hp.outer).Tilt R
  prescribed : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
    data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
    let Z := spherical n hp.inner hp.outer
    R.f (data s x.val) =
      f (sin (s x.val) * (Z.tilt s x.val)⁻¹,Z.graph s x.val,Z.normal s x.val)
  principal : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
    data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
    let Z := spherical n hp.inner hp.outer
    ∃ d : Fin n → Tangent x, Orthonormal ℝ (fun i => fderiv ℝ (Z.graph s) x.val (d i).val) ∧
      ∀ i, fderiv ℝ (Z.normal s) x.val (d i).val =
        R.κ (data s x.val) i • fderiv ℝ (Z.graph s) x.val (d i).val

theorem embedded (hp : SphericalData F f a b) (H : R.Solution a b s) :
    InjOn ((spherical n hp.inner hp.outer).graph s) (sphere 0 1) := by
  intro x hx y hy he
  exact congrArg Subtype.val ((spherical n hp.inner hp.outer).injective
    _ (H.height ⟨x,hx⟩) _ (H.height ⟨y,hy⟩) ⟨x,hx⟩ ⟨y,hy⟩ he)

theorem northern (hp : SphericalData F f a b) (H : R.Solution a b s)
    (x : Directions n) :
    0 < (spherical n hp.inner hp.outer).graph s x.val (Fin.last (n+1)) := by
  rw [← RoundSphere.height,Geometry.graph,spherical_point,point_height]
  exact (warping_pos (hp.inner.trans_le (H.height x).1)
    ((H.height x).2.trans_lt hp.outer)).2

theorem perpendicular (h : (spherical n ha hb).At s x) (v : Tangent x) :
    ⟪(spherical n ha hb).normal s x.val,
      fderiv ℝ ((spherical n ha hb).graph s) x.val v.val⟫ = 0 := by
  simpa only [spherical,warped,quad,sub_self,zero_mul,add_zero] using h.orthogonal v.prop

end SphereGraph

end ParabolicCurvature.Analysis
