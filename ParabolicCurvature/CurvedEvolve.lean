import ParabolicCurvature.CurvedUnique
import ParabolicCurvature.CurvedCharts

/-! # Smooth normal motion, uniqueness and convergence in polar coordinates -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis
open Polar LabelFlow Continuation Space


namespace Polar
variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m}
    {Z : Geometry n m a b}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

/-- Smooth convergence is expressed in the fixed angular parametrization.
Motion has the same image on each slice and solves the normal velocity law. -/
structure EvolutionResult (Z : Geometry n m a b) (R : RadialEquation F m)
    (u : ℝ → Ambient n → ℝ) (s : Ambient n → ℝ) : Prop where
  radial : R.LongTime a b u s
  normal : ∃ P : Motion Z R (Ici 0) u,
    (∀ y : Directions n, P.X 0 y.val = Z.chart (m.initial a b,y.val)) ∧
    ∀ v, Global R.G R.Ω v → v 0 = (fun _ => m.initial a b) →
      ∀ Q : Motion Z R (Ici 0) v, ∀ t ∈ Ici 0,
        P.η t = Q.η t ∧ ∀ y : Directions n,
          P.X t y.val = Q.X t y.val ∧ P.N t y.val = Q.N t y.val
  smooth_limit : ∀ j, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ j (Z.graph (u t)))
      (iteratedFDeriv ℝ j (Z.graph s)) atTop (sphere (0 : Ambient n) 1)
  normal_limit : ∀ j, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ j (Z.normal (u t)))
      (iteratedFDeriv ℝ j (Z.normal s)) atTop (sphere (0 : Ambient n) 1)

theorem evolve (H : R.LongTime a b u s) (ht : Z.Tilt R) : EvolutionResult Z R u s := by
  obtain ⟨P⟩ := motion H ht
  exact ⟨H,⟨P,initial H P,fun _ B hv Q => Motion.unique P Q H B hv ht⟩,
    graph_limit H Z,normal_limit H ht⟩


open RadialEquation

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Use the same curvatures and datum in the local frames and radial
coordinates of a smooth normal motion. The polar velocity equation is proved separately. -/
def Frames (Z : Geometry n m a b) (R : RadialEquation F m)
    (U : Type) [NormedAddCommGroup U] [NormedSpace ℝ U]
    (rule : ∀ t, SliceSlab F U t → Prop) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ u : ℝ → Ambient n → ℝ, R.Finite a b T u →
    (∀ t ∈ Icc 0 T, ∀ x : Directions n, u t x.val ∈ Icc a b) →
    Motion Z R (Icc 0 T) u → ∀ t ∈ Ioo 0 T,
      ∃ S : SliceSlab F U t, rule t S ∧ Nonempty (ParabolicCurvature.Evolution.Slab.Timed S) ∧
        R.RepresentsGraph u S

theorem Frames.charts {rule : ∀ t, SliceSlab F U t → Prop}
    (h : Frames Z R U rule) (ht : Z.Tilt R) : R.Charts a b U rule := by
  intro T hT u hu hr
  obtain ⟨P⟩ := finite_motion hu.2 hT ht hr
  exact h T hT u hu hr P

end Polar

end ParabolicCurvature.Analysis
