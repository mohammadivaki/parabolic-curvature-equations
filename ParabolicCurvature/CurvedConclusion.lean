import ParabolicCurvature.PolarMotionInitial
import ParabolicCurvature.CurvedLabelEmbedding

/-! # The initial parametrization in Theorem 3.2 -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u v : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {I : Set ℝ} {R : RadialEquation F m}
    {x : Directions n} {Z : Geometry n m a b}


/-- Uniqueness on every finite interval for a smooth admissible competing
normal motion with the prescribed initial embedding. -/
def Motion.Unique (P : Motion Z R (Ici 0) u) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ v, SmoothAlong v (Icc 0 T) →
        (∀ t ∈ Icc 0 T, ∀ x : Directions n, v t x.val ∈ Icc a b) →
        (∀ t ∈ Icc 0 T, ∀ x : Directions n, data (v t) x.val ∈ R.Ω) →
        ∀ C : Motion Z R (Icc 0 T) v,
        (∀ y : Directions n, C.X 0 y.val = P.X 0 y.val) →
        ∀ t ∈ Icc 0 T, P.η t = C.η t ∧ ∀ y : Directions n,
          P.X t y.val = C.X t y.val ∧ P.N t y.val = C.N t y.val

/-- The convergence of the graph is smooth. In the initial parametrization
the embeddings and their unit normals converge uniformly. -/
structure NormalConclusion (Z : Geometry n m a b) (R : RadialEquation F m)
    (u : ℝ → Ambient n → ℝ) (s : Ambient n → ℝ) : Prop extends EvolutionResult Z R u s where
  initial_labels : ∃ (P : Motion Z R (Ici 0) u) (ξ : Directions n → Directions n),
    (∀ y : Directions n, P.X 0 y.val = Z.chart (m.initial a b,y.val)) ∧ P.Unique ∧
    IsClosedEmbedding ξ ∧ Function.Surjective ξ ∧ TendstoUniformly P.η ξ atTop ∧
    IsClosedEmbedding (fun y => Z.graph s (ξ y).val) ∧
    range (fun y => Z.graph s (ξ y).val) = range (fun x : Directions n => Z.graph s x.val) ∧
    TendstoUniformly (fun t (y : Directions n) => P.X t y.val) (fun y => Z.graph s (ξ y).val) atTop ∧
    TendstoUniformly (fun t (y : Directions n) => P.N t y.val) (fun y => Z.normal s (ξ y).val) atTop

theorem EvolutionResult.with_labels (H : EvolutionResult Z R u s) (hz : Z.Tilt R)
    (Q : Quadric Z) (hd : ∀ r ∈ Icc a b, 0 < deriv Z.θ r) (hab : a ≤ b) :
    NormalConclusion Z R u s := by
  obtain ⟨P,hP,hU⟩ := H.unique_initial_embedding_finite hz Q hd hab
  obtain ⟨ξ,hc,hξ,hη,hr,hX,hN⟩ := P.label_embedding H hz
  have he : IsClosedEmbedding (fun y => Z.graph s (ξ y).val) := by
    have hc' := hX.continuous (((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
      (P.geometry t ht).embedded.continuous).frequently)
    apply hc'.isClosedEmbedding
    intro y z h
    exact hc.injective (Z.injective _ (H.radial.stationary.height (ξ y)) _
      (H.radial.stationary.height (ξ z)) _ _ h)
  exact ⟨H,P,ξ,hP,hU,hc,hξ,hη,he,hr,hX,hN⟩

end ParabolicCurvature.Analysis.Polar
