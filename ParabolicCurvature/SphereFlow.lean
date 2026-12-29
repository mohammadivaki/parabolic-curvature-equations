import ParabolicCurvature.SphereGraph
import ParabolicCurvature.CurvedQuadrics
import ParabolicCurvature.CurvedEvolve
import ParabolicCurvature.Spherical

/-! # The spherical case of Theorem 3.2 and Corollary 3.6 -/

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
variable {hp : SphericalData F f a b}

def limit (H : R.Solution a b s) (J : Coordinates R hp) : SphericalSurface n where
  X := (spherical n hp.inner hp.outer).graph s
  ν := (spherical n hp.inner hp.outer).normal s
  κ := fun x => R.κ (data s x.val)
  regular := fun x => (regular hp H x).smooth_graph
  smoothNormal := fun x => regularNormal (regular hp H x)
  embedded := embedded hp H
  sphere := fun x => (spherical_annulus hp.inner hp.outer s x (H.height x)).1
  northern := northern hp H
  unit := fun x => unit (regular hp H x)
  tangent := spherical_tangent hp.inner hp.outer s
  normal := fun x => perpendicular (regular hp H x)
  orientation := fun x => by
    rw [spherical_support]
    exact mul_pos ((spherical n hp.inner hp.outer).positive _ (H.height x))
      (inv_pos.mpr (regular hp H x).pos)
  strictlyConvex := H.strict
  principal := fun x => J.principal s H.smooth x (H.admissible x) (H.height x)

theorem equation (H : R.Solution a b s) (J : Coordinates R hp) (x : Directions n) :
    let M := limit H J
    F (M.κ x) = f (M.s x,M.X x.val,M.ν x.val) := by
  dsimp only [limit,SphericalSurface.s]
  rw [H.equation x,spherical_support]
  exact J.prescribed s H.smooth x (H.admissible x) (H.height x)

end SphereGraph

variable {U P : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [TopologicalSpace P] [CompactSpace P]

/-- Geometric coordinate data used to write the radial and dual equations
and identify the local evolution of the second fundamental form. -/
structure SphereConstruction (U P : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [TopologicalSpace P] (hF : Assumption31i F) (hp : SphericalData F f a b) where
  R : RadialEquation F .riemannian
  geometric : SphereGraph.Coordinates R hp
  polar : R.Duality a b P
  frames : Frames (spherical n hp.inner hp.outer) R U (fun _ S =>
    S.Curved (SphericalMotion.region hp) (SphericalMotion.prescribed f) ∧
    S.Starts (SphericalMotion.initial hp hF))

theorem theorem_3_2_sphere (hF : Assumption31i F) (hi : Assumption31iii F)
    (hp : SphericalData F f a b) (J : SphereConstruction U P hF hp) :
    ∃ u s, EvolutionResult (spherical n hp.inner hp.outer) J.R u s ∧
      ∃ M : SphericalSurface n,
        M.X = (spherical n hp.inner hp.outer).graph s ∧
        M.ν = (spherical n hp.inner hp.outer).normal s ∧
        (∀ x : Directions n, M.X x.val ∈ annulus n a b) ∧
        ∀ x, F (M.κ x) = f (M.s x,M.X x.val,M.ν x.val) := by
  have B := RadialEquation.barriers_sphere hF hp J.geometric.critical
  obtain ⟨u,s,H⟩ := RadialEquation.continuation_sphere hF hi hp B J.polar
    (J.frames.charts J.geometric.tilt)
  exact ⟨u,s,evolve H J.geometric.tilt,SphereGraph.limit H.stationary J.geometric,rfl,rfl,
    fun x => spherical_annulus hp.inner hp.outer s x (H.stationary.height x),
    SphereGraph.equation H.stationary J.geometric⟩

theorem corollary_3_6 {φ : Ambient (n+1) → ℝ} (hF : Assumption31i F)
    (hi : Assumption31iii F) (hq : 2 < q) (hφ : PositiveSmooth φ)
    (J : ∀ a b c, 0 < c → ∀ hp : SphericalData F (sphericalPower c q φ) a b,
      Nonempty (SphereConstruction U P hF hp)) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : SphericalSurface n,
      ∀ x, F (M.κ x) = c * (M.s x) ^ (1-q) * φ (M.ν x.val) := by
  obtain ⟨b,hb,hb'⟩ := exists_between Real.pi_div_two_pos
  obtain ⟨c,a,hc,hp⟩ := sphericalPower_data hF hq hφ hb hb'
  obtain ⟨K⟩ := J a b c hc hp
  obtain ⟨_,_,_,M,_,_,_,he⟩ := theorem_3_2_sphere hF hi hp K
  exact ⟨c,hc,M,he⟩

end ParabolicCurvature.Analysis
