import ParabolicCurvature.PolarSourceModels

/-! # Evaluation of the source at a critical direction -/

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

variable {z : Point n} {J : Set ℝ} {ha : 0 < a} {hb : b < π / 2}
    {f : SphericalDatum n} {g : Point n → ℝ}

theorem sphere_radial (ha : 0 < a) (hb : b < π / 2) (r : ℝ) (u : Ambient n) :
    (spherical n ha hb).radial r u = RoundSphere.normal r u := by
  change fderiv ℝ (surface sin cos) (r,u) (1,0) = _
  rw [surface_derivative contDiff_sin contDiff_cos,Real.deriv_sin,Real.deriv_cos]
  simp [RoundSphere.normal,sub_eq_add_neg]

theorem hyperbolic_radial (ha : 0 < a) (b r : ℝ) (u : Ambient n) :
    (hyperbolic n ha b).radial r u = HyperbolicMotion.normal r u := by
  change fderiv ℝ (surface sinh cosh) (r,u) (1,0) = _
  rw [surface_derivative contDiff_sinh contDiff_cosh,Real.deriv_sinh,Real.deriv_cosh]
  simp [HyperbolicMotion.normal]

theorem lorentzian_radial (hm : m.σ = -1) (a b r : ℝ) (u : Ambient n) :
    (lorentzian n m hm a b).radial r u = HyperbolicMotion.point r u := by
  change fderiv ℝ (surface cosh sinh) (r,u) (1,0) = _
  rw [surface_derivative contDiff_cosh contDiff_sinh,Real.deriv_sinh,Real.deriv_cosh]
  simp [HyperbolicMotion.point]

theorem SourceRealization.sphere_critical (H : SourceRealization (spherical n ha hb) J f g)
    (hz : z ∈ base .riemannian sin J n) (hu : ‖z.1.1‖ = 1)
    (hp : z.2 = 0) (hr : z.1.2.1 ∈ Icc a b) :
    g z = f (sin z.1.2.1,RoundSphere.point z.1.2.1 z.1.1,RoundSphere.normal z.1.2.1 z.1.1) := by
  rw [H.critical hz hu hp hr,sphere_radial]
  rfl

theorem SourceRealization.hyperbolic_critical (H : SourceRealization (hyperbolic n ha b) J f g)
    (hz : z ∈ base .riemannian sinh J n) (hu : ‖z.1.1‖ = 1)
    (hp : z.2 = 0) (hr : z.1.2.1 ∈ Icc a b) :
    g z = f (sinh z.1.2.1,HyperbolicMotion.point z.1.2.1 z.1.1,
      HyperbolicMotion.normal z.1.2.1 z.1.1) := by
  rw [H.critical hz hu hp hr,hyperbolic_radial]
  rfl

theorem SourceRealization.deSitter_critical (H : SourceRealization (deSitter n a b) J f g)
    (hz : z ∈ base .deSitter cosh J n) (hu : ‖z.1.1‖ = 1)
    (hp : z.2 = 0) (hr : z.1.2.1 ∈ Icc a b) :
    g z = f (cosh z.1.2.1,HyperbolicMotion.normal z.1.2.1 z.1.1,
      HyperbolicMotion.point z.1.2.1 z.1.1) := by
  have he : (deSitter n a b).radial z.1.2.1 z.1.1 =
      HyperbolicMotion.point z.1.2.1 z.1.1 := lorentzian_radial (m:=.deSitter) rfl a b _ _
  rw [H.critical hz hu hp hr,he]
  rfl

end ParabolicCurvature.Analysis.Polar
