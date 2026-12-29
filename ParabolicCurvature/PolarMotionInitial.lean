import ParabolicCurvature.PolarMotionEquation

/-! # Uniqueness for normal motions with the prescribed initial embedding -/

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


theorem Quadric.height_eq {c d : ℝ} (Q : Quadric Z)
    (hd : ∀ r ∈ Icc a b, 0 < deriv Z.θ r) (hc : c ∈ Icc a b) (hd' : d ∈ Icc a b)
    (x : Directions n) (he : Z.chart (c,x.val) = Z.chart (d,x.val)) : c = d := by
  have hm : StrictMonoOn Z.θ (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) Q.smooth.continuous.continuousOn
      (fun r hr => hd r (interior_subset hr))
  rw [Q.chart] at he
  have hβ : Q.β c = Q.β d := by
    simpa [surface,inner_add_right,real_inner_smul_right,RoundSphere.orthogonal] using
      congrArg (fun z => ⟪(RoundSphere.pole n).val,z⟫) he
  simp only [surface,hβ,add_left_inj] at he
  have hθ : Z.θ c = Z.θ d := by
    simpa [norm_smul,abs_of_pos (Z.positive _ hc),abs_of_pos (Z.positive _ hd')] using
      congrArg norm he
  exact hm.injOn hc hd' hθ

theorem Motion.initial_height (P : Motion Z R I v) (Q : Quadric Z)
    (hd : ∀ r ∈ Icc a b, 0 < deriv Z.θ r) (hi : 0 ∈ I) (hab : a ≤ b)
    (hr : ∀ x : Directions n, v 0 x.val ∈ Icc a b)
    (h₀ : ∀ x : Directions n, P.X 0 x.val = Z.chart (m.initial a b,x.val)) :
    ∀ x : Directions n, v 0 x.val = m.initial a b := by
  intro x
  have he := h₀ x
  rw [(P.geometry _ hi).position,P.initial,Geometry.graph] at he
  exact Q.height_eq hd (hr x) (by cases m <;> simp [CurvedLaw.initial,hab]) x he

theorem EvolutionResult.unique_initial_embedding (H : EvolutionResult Z R u s) (hz : Z.Tilt R)
    (Q : Quadric Z) (hd : ∀ r ∈ Icc a b, 0 < deriv Z.θ r) (hab : a ≤ b) :
    ∃ P : Motion Z R (Ici 0) u,
      (∀ y : Directions n, P.X 0 y.val = Z.chart (m.initial a b,y.val)) ∧
      ∀ v, SmoothAlong v (Ici 0) →
        (∀ t ∈ Ici 0, ∀ x : Directions n, v t x.val ∈ Icc a b) →
        (∀ t ∈ Ici 0, ∀ x : Directions n, data (v t) x.val ∈ R.Ω) →
        ∀ C : Motion Z R (Ici 0) v,
        (∀ y : Directions n, C.X 0 y.val = P.X 0 y.val) →
        ∀ t ∈ Ici 0, P.η t = C.η t ∧ ∀ y : Directions n,
          P.X t y.val = C.X t y.val ∧ P.N t y.val = C.N t y.val := by
  obtain ⟨P,hP,h⟩ := H.normal_unique hz
  refine ⟨P,hP,fun v hs hr ha C h₀ => ?_⟩
  have hi : (0:ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  exact h v hs (C.initial_height Q hd hi hab (hr 0 hi) (fun y => (h₀ y).trans (hP y))) hr ha C

theorem EvolutionResult.unique_initial_embedding_finite (H : EvolutionResult Z R u s)
    (hz : Z.Tilt R) (Q : Quadric Z) (hd : ∀ r ∈ Icc a b, 0 < deriv Z.θ r) (hab : a ≤ b) :
    ∃ P : Motion Z R (Ici 0) u,
      (∀ y : Directions n, P.X 0 y.val = Z.chart (m.initial a b,y.val)) ∧
      ∀ T : ℝ, 0 < T → ∀ v, SmoothAlong v (Icc 0 T) →
        (∀ t ∈ Icc 0 T, ∀ x : Directions n, v t x.val ∈ Icc a b) →
        (∀ t ∈ Icc 0 T, ∀ x : Directions n, data (v t) x.val ∈ R.Ω) →
        ∀ C : Motion Z R (Icc 0 T) v,
        (∀ y : Directions n, C.X 0 y.val = P.X 0 y.val) →
        ∀ t ∈ Icc 0 T, P.η t = C.η t ∧ ∀ y : Directions n,
          P.X t y.val = C.X t y.val ∧ P.N t y.val = C.N t y.val := by
  obtain ⟨P,hP,h⟩ := H.normal_unique_finite hz
  refine ⟨P,hP,fun T hT v hs hr ha C h₀ => ?_⟩
  have hi : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  exact h T hT v hs (C.initial_height Q hd hi hab (hr 0 hi)
    (fun y => (h₀ y).trans (hP y))) hr ha C

end ParabolicCurvature.Analysis.Polar
