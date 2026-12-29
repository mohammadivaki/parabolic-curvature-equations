module

public import ParabolicCurvature.Analysis.Interior
public import ParabolicCurvature.Analysis.Initial

/-! # Uniform estimates away from the initial time -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti.PDE
open scoped Matrix.Norms.Elementwise

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open LabelFlow Continuation

variable {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {u v : ℝ → Ambient n → ℝ} {I J : Set ℝ} {R : ℝ}

open Radial.SmoothSymbol (sym sym_hessian sym_apply raw_apply)

namespace EK

variable {q : Jet n} {x : Ambient n} {f : Ambient n → ℝ} {K : Set (Point n)}
    {A B : Mat n} {r a b : ℝ} {J : Set (Jet n)}

variable {U P : Set (Ambient n)}

theorem later (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (he : Parabolic G Ω) (hconc : Concave G Ω) (hc : IsCompact K) (hj : K ⊆ Ω)
    (hp : IsCompact P) (hpo : P ⊆ offZero n) (hu : IsCompact U) (huP : U ⊆ interior P)
    (hr : r ∈ Ioc (0:ℝ) 1) (m : ℕ) :
    ∃ C : ℝ, ∀ T u, Flow G Ω (Icc 0 T) u →
      (∀ t ∈ Icc 0 T, ∀ x : Directions n, data (u t) x.val ∈ K) →
      ∀ t ∈ Ico r T, ∀ x ∈ U, ‖iteratedFDeriv ℝ m (u t) x‖ ≤ C := by
  obtain ⟨C,hC⟩ := interior_estimate ho hg he hconc (jets_compact hp hpo hc)
    (jets_inside hpo hj) isOpen_interior hu huP hr.1 m
  refine ⟨C,?_⟩
  intro T u F hK t ht x hx
  have hw := window_solves F ho hg hK hpo hr (sub_nonneg.mpr ht.1)
    (by rw [add_sub_cancel]; exact ht.2)
  simpa only [window,add_sub_cancel] using hC _ hw x hx

end EK

end ParabolicCurvature.Analysis
