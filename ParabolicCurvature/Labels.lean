module

public import ParabolicCurvature.LabelsODE

/-! # The purely normal Euclidean motion from a scalar support equation

The hypersurface at time t is the inverse Gauss map parametrized by the
moving normals. The velocity contains no tangential component. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {F : Point n → ℝ} {Ω : Set (Point n)} {s u : ℝ → Ambient n → ℝ}
    {I : Set ℝ} {T t : ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

/-- Both the moving normals and the position have ambient smooth extensions.
Their restrictions parametrize the sphere and the evolving hypersurface. -/
structure NormalMotion (F : Point n → ℝ) (I : Set ℝ) (u : ℝ → Ambient n → ℝ) where
  M : ℝ → Ambient n → Ambient n
  ν : ℝ → Directions n → Directions n
  X : ℝ → Ambient n → Ambient n
  start : ∀ y, ν 0 y = y
  labels : ∀ t ∈ I, Labels (M t) (ν t)
  smooth_labels : ∀ t ∈ I, ∀ y : Directions n, ContDiffAt ℝ ∞ M.uncurry (t,y.val)
  position : ∀ t ∈ I, ∀ y : Directions n, X t y.val = G u t (ν t y).val
  smooth : ∀ t ∈ I, ∀ y : Directions n, ContDiffAt ℝ ∞ X.uncurry (t,y.val)
  velocity : ∀ t ∈ I, ∀ y : Directions n, HasDerivAt (fun r => X r y.val)
    (F (data (u t) (ν t y).val) • (ν t y).val) t
  outward : ∀ t ∈ I, Embedding.Outward (restrictPosition (X t)) (ν t)
  embedded : ∀ t ∈ I, Function.Injective (fun y : Directions n => X t y.val)
  immersed : ∀ t ∈ I, Immersed (restrictPosition (X t))

theorem SupportPath.normal (H : SupportPath I s) (P : MovingLabels I s)
    (he : EqOn s u I)
    (hd : ∀ t ∈ I, ∀ y : Directions n, dt s t y.val = F (data (u t) y.val)) :
    Nonempty (NormalMotion F I u) := by
  let X := fun r x => G s r (P.M r x)
  have hs (r) (hr : r ∈ I) (y : Directions n) :
      ContDiffAt ℝ ∞ X.uncurry (r,y.val) := by
    have hg : ContDiffAt ℝ ∞ (G s).uncurry (r,P.M r y.val) := by
      rw [(P.labels r hr).value]
      exact H.smooth_G hr _
    exact hg.comp (f:=fun a : ℝ × Ambient n => (a.1,P.M.uncurry a))
      (r,y.val) (contDiffAt_fst.prodMk (P.smooth r hr y))
  have hm (r) (hr : r ∈ I) (y : Directions n) :
      restrictPosition (X r) y = X r y.val := (near_position (hs r hr)).self_of_nhds y
  have hp (r) (hr : r ∈ I) : Embedding.Outward (restrictPosition (X r)) (P.ν r) ∧
      Function.Injective (restrictPosition (X r)) ∧ Immersed (restrictPosition (X r)) := by
    obtain ⟨B,hB,hb⟩ := H.model hr
    have hv (y : Directions n) : restrictPosition (X r) y = 0 + B.embedding (P.ν r y) := by
      rw [hm r hr,zero_add]
      unfold X
      rw [(P.labels r hr).value,gauss_eq hB]
      rfl
    obtain ⟨ho,hi⟩ := translated_geometry hb (P.labels r hr).bijective hv
    exact ⟨ho,hi,(P.labels r hr).immersion hb hv⟩
  refine ⟨⟨P.M,P.ν,X,P.start,P.labels,P.smooth,?_,hs,?_,fun t ht => (hp t ht).1,?_,
    fun t ht => (hp t ht).2.2⟩⟩
  · intro t ht y
    unfold X
    rw [(P.labels t ht).value,G,G,he ht]
  · intro t ht y
    have h := H.along ht (γ:=fun r => P.M r y.val) ((P.labels t ht).value y) (P.equation t ht y)
    rw [hd t ht] at h
    exact h
  intro t ht y z hyz
  apply (hp t ht).2.1
  rw [hm t ht,hm t ht]
  exact hyz

theorem Flow.extension_speed (A : Flow F Ω (Icc 0 T) u) (hT : 0 < T)
    (he : EqOn s u (Icc 0 T)) (hs : SmoothAlong s (Icc 0 T)) (t : ℝ) (ht : t ∈ Icc 0 T)
    (y : Directions n) : dt s t y.val = F (data (u t) y.val) := by
  have hd := has_dt ((hs t ht y).differentiableAt (by simp))
  have hg := (A.eqn t ht y).2.congr (f₁:=fun r => s r y.val)
    (fun r hr => congrFun (he hr) _) (congrFun (he ht) _)
  have hu := uniqueDiffOn_Icc hT t ht
  exact (hd.hasDerivWithinAt.derivWithin hu).symm.trans (hg.derivWithin hu)

theorem Flow.normal_motion (A : Flow F Ω (Icc 0 T) u) (hT : 0 < T) (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ F Ω)
    (hc : ∀ t ∈ Icc 0 T, ∃ B : WeakLimit.Support (Ambient n) n, B.s = u t ∧ B.Strict) :
    Nonempty (NormalMotion F (Icc 0 T) u) := by
  obtain ⟨s,hs,he⟩ := A.extension hT ho hg
  have H : SupportPath (Icc 0 T) s := ⟨hs,fun {t} ht => by rw [he ht]; exact hc t ht⟩
  obtain ⟨P⟩ := H.finite
  exact H.normal P he (A.extension_speed hT he hs)

theorem Global.normal_motion (A : Global F Ω u) (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ F Ω)
    (hc : ∀ t ∈ Ici 0, ∃ B : WeakLimit.Support (Ambient n) n, B.s = u t ∧ B.Strict) :
    Nonempty (NormalMotion F (Ici 0) u) := by
  obtain ⟨s,hs,he⟩ := A.extension ho hg
  have H : SupportPath (Ici 0) s := ⟨hs,fun {t} ht => by rw [he ht]; exact hc t ht⟩
  obtain ⟨P⟩ := H.infinite
  refine H.normal P he ?_
  intro t ht
  have hT : 0 < t+1 := add_pos_of_nonneg_of_pos ht one_pos
  exact (A _ hT).extension_speed hT (he.mono Icc_subset_Ici_self)
    (fun r hr => hs r hr.1) t ⟨ht,(lt_add_one _).le⟩

end ParabolicCurvature.Analysis
