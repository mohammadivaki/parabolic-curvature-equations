import ParabolicCurvature.QuadFrames
import ParabolicCurvature.PolarTilt
import ParabolicCurvature.QuadRepresentative
import ParabolicCurvature.SphereFlow
import ParabolicCurvature.LorentzFlow

/-! # The three reciprocal flows in the space forms of Theorem 3.2 -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


open Real RoundSphere

def FullDual : Prop :=
  ∀ {n : ℕ} {F : (Fin n → ℝ) → ℝ} {m : CurvedLaw}
    {w d : ℝ → ℝ} {J : Set ℝ} {a b : ℝ} {f : Point n → ℝ}
    (hF : Assumption31i F) (_ : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (W : Projective m w d J) (_ : Icc a b ⊆ J) (H : RadialSource m w J f)
    (_ : m.law = .reciprocal),
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P),
      Nonempty ((radial hF W.toWarping H).Duality a b P)

namespace FullDual

variable (D : FullDual)
include D

theorem sphere {f : SphericalDatum n}
    (hF : Assumption31i F) (hi : Assumption31iii F)
    (hp : SphericalData F f a b) :
    ∃ (g : Point n → ℝ) (H : SourceRealization (spherical n hp.inner hp.outer)
        (Ioo 0 (π/2)) f g), ∃ u s,
      EvolutionResult (spherical n hp.inner hp.outer)
        (radial hF sin_projective.toWarping H.source) u s ∧
      ∃ M : SphericalSurface n,
        M.X = (spherical n hp.inner hp.outer).graph s ∧
        M.ν = (spherical n hp.inner hp.outer).normal s ∧
        (∀ x : Directions n, M.X x.val ∈ annulus n a b) ∧
        ∀ x, F (M.κ x) = f (M.s x,M.X x.val,M.ν x.val) := by
  let W := sin_projective
  obtain ⟨g,H⟩ := sphere_source hp (Strip.sphere_representative hp) W.toWarping
  have hJ : Icc a b ⊆ Ioo 0 (π/2) := fun _ h =>
    ⟨hp.inner.trans_le h.1,h.2.trans_lt hp.outer⟩
  have C := H.sphere_coordinates hp hF W.toWarping hJ
  obtain ⟨P,hP,hC,⟨B⟩⟩ := D hF hi.inverse_concave W hJ H.source rfl
  let : TopologicalSpace P := hP
  let : CompactSpace P := hC
  have hκ := (sphere_principal_iff hp.inner hp.outer).mpr C.principal
  have A := frames_sphere hF hp C.critical C.tilt hκ C.prescribed
    (radial_continuous hF W.toWarping H.source)
  let K : SphereConstruction (FrameSpace n) P hF hp :=
    ⟨radial hF W.toWarping H.source,C,B,A⟩
  exact ⟨g,H,theorem_3_2_sphere hF hi hp K⟩

theorem hyperbolic_case {f : HyperbolicDatum n}
    (hF : Assumption31i F) (hi : Assumption31ii F)
    (hp : HyperbolicData F f a b) :
    ∃ (g : Point n → ℝ) (H : SourceRealization (hyperbolic n hp.inner b) (Ioi 0) f g), ∃ u s,
      EvolutionResult (hyperbolic n hp.inner b)
        (radial hF sinh_projective.toWarping H.source) u s ∧
      ∃ M : HyperbolicSurface n,
        M.X = (hyperbolic n hp.inner b).graph s ∧
        M.ν = (hyperbolic n hp.inner b).normal s ∧
        (∀ x : Directions n, M.X x.val ∈ HyperbolicMotion.annulus n a b) ∧
        ∀ x, F (M.κ x) = f (M.s x,M.X x.val,M.ν x.val) := by
  let W := sinh_projective
  obtain ⟨g,H⟩ := hyperbolic_source hp (Strip.hyperbolic_representative hp) W.toWarping
  have hJ : Icc a b ⊆ Ioi 0 := fun _ h => hp.inner.trans_le h.1
  obtain ⟨hc,ht,hκ,hd⟩ := H.hyperbolic_coordinates hp hF W.toWarping hJ
  obtain ⟨P,hP,hC,⟨B⟩⟩ := D hF hi.inverse_concave W hJ H.source rfl
  let : TopologicalSpace P := hP
  let : CompactSpace P := hC
  have A := frames_hyperbolic hF hp hc ht hκ hd
    (radial_continuous hF W.toWarping H.source)
  let K : HyperbolicConstruction (FrameSpace n) P hF hp :=
    ⟨radial hF W.toWarping H.source,hc,ht,hκ,hd,B,A⟩
  exact ⟨g,H,theorem_3_2_hyperbolic hF hi hp K⟩

theorem deSitter_case {f : DeSitterDatum n}
    (hF : Assumption31i F) (hi : Assumption31iv F)
    (hp : DeSitterData F f a b) :
    ∃ (g : Point n → ℝ) (H : SourceRealization (deSitter n a b) (Ioi 0) f g), ∃ u s,
      EvolutionResult (deSitter n a b)
        (radial hF (cosh_projective (m:=.deSitter) rfl).toWarping H.source) u s ∧
      ∃ M : DeSitterSurface n,
        M.X = (deSitter n a b).graph s ∧
        M.ν = (deSitter n a b).normal s ∧
        (∀ x : Directions n, M.X x.val ∈ DeSitterMotion.annulus n a b) ∧
        ∀ x, F (M.κ x) = f (M.s x,M.X x.val,M.ν x.val) := by
  let W := (cosh_projective (m:=.deSitter) rfl)
  obtain ⟨g,H⟩ := deSitter_source hp (Strip.deSitter_representative hp) W.toWarping
  have hJ : Icc a b ⊆ Ioi 0 := fun _ h => hp.inner.trans_le h.1
  obtain ⟨hc,ht,hκ,hd⟩ := H.deSitter_coordinates hp hF W.toWarping hJ
  obtain ⟨P,hP,hC,⟨B⟩⟩ := D hF (hF.inverse_concave_of_convex hi.convex) W hJ H.source rfl
  let : TopologicalSpace P := hP
  let : CompactSpace P := hC
  have A := frames_deSitter hF hp hc ht hκ hd
    (radial_continuous hF W.toWarping H.source)
  let K : DeSitterConstruction (FrameSpace n) P hp :=
    ⟨radial hF W.toWarping H.source,hc,ht,hκ,hd,B,A⟩
  exact ⟨g,H,theorem_3_2_deSitter hF hi hp K⟩

theorem corollary {φ : Ambient (n+1) → ℝ} {q : ℝ} (hF : Assumption31i F)
    (hi : Assumption31iii F) (hq : 2 < q) (hφ : PositiveSmooth φ) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : SphericalSurface n,
      ∀ x, F (M.κ x) = c * (M.s x) ^ (1-q) * φ (M.ν x.val) := by
  obtain ⟨b,hb,hb'⟩ := exists_between Real.pi_div_two_pos
  obtain ⟨c,a,hc,hp⟩ := sphericalPower_data hF hq hφ hb hb'
  obtain ⟨_,_,_,_,_,M,_,_,_,he⟩ := D.sphere hF hi hp
  exact ⟨c,hc,M,he⟩

end FullDual

end ParabolicCurvature.Analysis.Polar
