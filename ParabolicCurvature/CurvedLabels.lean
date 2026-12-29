import ParabolicCurvature.Labels

/-! # The angular equation on finite and infinite intervals

The cutoff on each finite interval is used only to construct the
trajectories. Uniqueness shows that the resulting maps agree on overlaps. -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Polar

variable {I : Set ℝ} {V : ℝ → Ambient n → Ambient n}

structure Tangential (I : Set ℝ) (V : ℝ → Ambient n → Ambient n) : Prop where
  tangent : ∀ t x, ⟪x,V t x⟫ = 0
  smooth : ∀ t ∈ I, ∀ x : Directions n, ContDiffAt ℝ ∞ V.uncurry (t,x.val)

structure MovingLabels (I : Set ℝ) (V : ℝ → Ambient n → Ambient n) where
  M : ℝ → Ambient n → Ambient n
  ν : ℝ → Directions n → Directions n
  start : ∀ y, ν 0 y = y
  labels : ∀ t ∈ I, Labels (M t) (ν t)
  smooth : ∀ t ∈ I, ∀ y : Directions n, ContDiffAt ℝ ∞ M.uncurry (t,y.val)
  equation : ∀ t ∈ I, ∀ y : Directions n,
    HasDerivAt (fun r => M r y.val) (V t (ν t y).val) t

theorem cutoff_agree {a b : ℝ} (A : Cutoff (V) a 0) (B : Cutoff (V) b 0)
    (ht : t ∈ Icc 0 a) (hb : t ≤ b) (y : Directions n) :
    A.flow 0 t y.val = B.flow 0 t y.val := by
  let A' : Cutoff (V) t 0 := ⟨A.V,A.K,A.lip,A.tangent,A.smooth,
    fun r hr => A.agrees r ⟨hr.1,hr.2.trans ht.2⟩⟩
  let B' : Cutoff (V) t 0 := ⟨B.V,B.K,B.lip,B.tangent,B.smooth,
    fun r hr => B.agrees r ⟨hr.1,hr.2.trans hb⟩⟩
  apply A'.compare B'
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  exact ((A.agrees r ⟨hr.1,hr.2.trans ht.2⟩ (A.sphereFlow 0 r y)).trans
    (B.agrees r ⟨hr.1,hr.2.trans hb⟩ (A.sphereFlow 0 r y)).symm).eq_of_nhds

theorem Tangential.moving (H : Tangential I V)
    (R a : ℝ → ℝ) (hR : ∀ b, Icc 0 (R b) ⊆ I)
    (ha : ∀ t ∈ I, t ∈ Icc 0 (R (a t)))
    (hl : ∀ t ∈ I, ∀ᶠ r in 𝓝 t,
      a r = a t ∨ r ∈ Icc 0 (R (a t)) ∧ r ≤ R (a r)) :
    Nonempty (MovingLabels I V) := by
  have hs (b : ℝ) (r) (hr : r ∈ Icc 0 (R b)) := H.smooth _ (hR b hr)
  let A (b : ℝ) := Classical.choice (cutoff_exists (H.tangent) (hs b) 0)
  let f := fun x : Ambient n => (directionOf x).val
  let M := fun t x => (A (a t)).flow 0 t (f x)
  let ν := fun t => (A (a t)).sphereFlow 0 t
  have he (t : ℝ) (ht : t ∈ I) :
      ∀ᶠ r in 𝓝 t, ∀ y : Directions n,
        (A (a r)).flow 0 r y.val = (A (a t)).flow 0 r y.val := by
    filter_upwards [hl t ht] with r hr y
    rcases hr with h|h
    · rw [h]
    exact (cutoff_agree _ _ h.1 h.2 _).symm
  have hf (y : Directions n) : f y.val = y.val := (radial_labels n).value y
  refine ⟨⟨M,ν,fun y => Subtype.ext ((A _).start 0 y.val),?_,?_,?_⟩⟩
  · intro t ht
    exact (radial_labels n).comp ((A (a t)).labels (hs _) (H.tangent) (ha _ ht))
  · intro t ht y
    have hg : ContDiffAt ℝ ∞ ((A (a t)).flow 0).uncurry (t,f y.val) := by
      rw [hf]
      exact (A (a t)).smooth_at (hs _) (H.tangent) (ha _ ht) y
    apply (hg.comp (f:=fun p : ℝ × Ambient n => (p.1,f p.2)) (t,y.val)
      (contDiffAt_fst.prodMk (((radial_labels n).smooth y).comp
        (f:=Prod.snd) (t,y.val) contDiffAt_snd))).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (t,y.val)).eventually (he t ht)] with p hp
    exact hp (directionOf p.2)
  intro t ht y
  apply ((A (a t)).solves (ha _ ht) y).congr_of_eventuallyEq
  filter_upwards [he t ht] with r hr
  unfold M
  rw [hf,hr y]

theorem Tangential.finite (H : Tangential (Icc 0 T) V) :
    Nonempty (MovingLabels (Icc 0 T) V) :=
  H.moving (fun _ => T) (fun _ => 0) (fun _ => Subset.rfl) (fun _ ht => ht)
    (fun _ _ => Eventually.of_forall (fun _ => Or.inl rfl))

theorem Tangential.infinite (H : Tangential (Ici 0) V) :
    Nonempty (MovingLabels (Ici 0) V) := by
  let a := fun t : ℝ => max 1 (t+1)
  have ht (t : ℝ) : t < a t := (lt_add_one _).trans_le (le_max_right _ _)
  refine H.moving id a (fun _ => Icc_subset_Ici_self) (fun t h => ⟨h,(ht t).le⟩) ?_
  intro t h
  rcases (show 0 ≤ t from h).eq_or_lt with h'|h'
  · subst t
    filter_upwards [Iio_mem_nhds (ht 0)] with r hr
    rcases le_or_gt 0 r with h₀|h₀
    · exact Or.inr ⟨⟨h₀,le_of_lt hr⟩,(ht r).le⟩
    exact Or.inl (by simp [a,max_eq_left (show r+1 ≤ 1 by linarith)])
  filter_upwards [Icc_mem_nhds h' (ht t)] with r hr
  exact Or.inr ⟨hr,(ht r).le⟩

end Polar

end ParabolicCurvature.Analysis
