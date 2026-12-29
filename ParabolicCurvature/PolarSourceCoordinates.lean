import ParabolicCurvature.PolarSourceCritical
import ParabolicCurvature.SphereGraph

/-! # Geometric interpretation of the reciprocal radial equations -/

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

variable {z : Point n} {J : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : SphericalDatum n} {g : Point n → ℝ}

namespace SourceRealization

theorem sphere_coordinates (hp : SphericalData F f a b)
    (H : SourceRealization (spherical n hp.inner hp.outer) J f g)
    (hF : Assumption31i F) (W : Warping sin cos J) (hi : Icc a b ⊆ J) :
    SphereGraph.Coordinates (radial hF W H.source) hp := by
  let Z := spherical n hp.inner hp.outer
  have W' : Warping Z.θ cos J := W
  have ht := radial_tilt (Z:=Z) hF W' H.source
  have hd : ∀ r ∈ Icc a b, deriv Z.θ r = cos r :=
    fun r _ => congrFun Real.deriv_sin r
  have hκ := radial_principal (Z:=Z) hF W' H.source
    (spherical_quadric hp.inner hp.outer) hd
  refine ⟨?_,ht,fun s _ x hz hr => H.datum s x hz.1 hr,spherical_orthonormal hκ⟩
  exact radial_critical hF W H.source hi
    (fun r u => f (sin r,RoundSphere.point r u,RoundSphere.normal r u))
    (fun _ hz hu h₀ hr => H.sphere_critical hz hu h₀ hr)

theorem hyperbolic_coordinates (hp : HyperbolicData F f a b)
    (H : SourceRealization (hyperbolic n hp.inner b) J f g)
    (hF : Assumption31i F) (W : Warping sinh cosh J) (hi : Icc a b ⊆ J) :
    let Z := hyperbolic n hp.inner b
    let R := radial hF W H.source
    R.HyperbolicGeometry f a b ∧ Z.Tilt R ∧ Z.Principal R ∧
    ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
      data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
      R.f (data s x.val) =
        f (sinh (s x.val) * (Z.tilt s x.val)⁻¹,Z.graph s x.val,Z.normal s x.val) := by
  intro Z R
  have W' : Warping Z.θ cosh J := W
  have hd : ∀ r ∈ Icc a b, deriv Z.θ r = cosh r :=
    fun r _ => congrFun Real.deriv_sinh r
  refine ⟨?_,radial_tilt (Z:=Z) hF W' H.source,radial_principal (Z:=Z)
    hF W' H.source (hyperbolic_quadric hp.inner b) hd,
    fun s _ x hz hr => H.datum s x hz.1 hr⟩
  exact radial_critical hF W H.source hi
    (fun r u => f (sinh r,HyperbolicMotion.point r u,HyperbolicMotion.normal r u))
    (fun _ hz hu h₀ hr => H.hyperbolic_critical hz hu h₀ hr)

theorem deSitter_coordinates (_hp : DeSitterData F f a b)
    (H : SourceRealization (deSitter n a b) J f g)
    (hF : Assumption31i F) (W : Warping cosh sinh J) (hi : Icc a b ⊆ J) :
    let Z := deSitter n a b
    let R := radial hF W H.source
    R.DeSitterGeometry f a b ∧ Z.Tilt R ∧ Z.Principal R ∧
    ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
      data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
      R.f (data s x.val) =
        f (cosh (s x.val) * (Z.tilt s x.val)⁻¹,Z.graph s x.val,Z.normal s x.val) := by
  intro Z R
  have W' : Warping Z.θ sinh J := W
  have hd : ∀ r ∈ Icc a b, deriv Z.θ r = sinh r :=
    fun r _ => congrFun Real.deriv_cosh r
  refine ⟨?_,radial_tilt (Z:=Z) hF W' H.source,radial_principal (Z:=Z)
    hF W' H.source (lorentzian_quadric (m:=.deSitter) rfl a b) hd,
    fun s _ x hz hr => H.datum s x hz.1 hr⟩
  exact radial_critical hF W H.source hi
    (fun r u => f (cosh r,HyperbolicMotion.normal r u,HyperbolicMotion.point r u))
    (fun _ hz hu h₀ hr => H.deSitter_critical hz hu h₀ hr)

end SourceRealization

end ParabolicCurvature.Analysis.Polar
