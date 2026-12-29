module

public import ParabolicCurvature.LabelsField

/-! # The trajectories of the normals

We use the tangential equation from ChristoffelMinkowski.LabelFlowODE.
Uniqueness for the ODE identifies the labels from different finite time
intervals. Thus a single family of labels works on the entire half-line. -/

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

structure MovingLabels (I : Set ℝ) (s : ℝ → Ambient n → ℝ) where
  M : ℝ → Ambient n → Ambient n
  ν : ℝ → Directions n → Directions n
  start : ∀ y, ν 0 y = y
  labels : ∀ t ∈ I, Labels (M t) (ν t)
  smooth : ∀ t ∈ I, ∀ y : Directions n, ContDiffAt ℝ ∞ M.uncurry (t,y.val)
  equation : ∀ t ∈ I, ∀ y : Directions n,
    HasDerivAt (fun r => M r y.val) (field s t (ν t y).val) t

theorem radial_labels (n : ℕ) :
    Labels (fun x => (directionOf x).val) (id : Directions n → Directions n) := by
  let f := fun x : Ambient n => (directionOf x).val
  have he (y : Directions n) : f y.val = y.val := by simp [f,direction_unit]
  have hs (y : Directions n) : ContDiffAt ℝ ∞ f y.val := by
    apply (unit_smooth (offZero_dir y)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (show y.val ≠ 0 from offZero_dir y)] with z hz
    simp [f,directionOf,hz,unit]
  refine ⟨he,Function.bijective_id,hs,?_⟩
  intro y
  have hd (v : Ambient n) (hv : v ∈ Tangent y) : fderiv ℝ f y.val v = v := by
    obtain ⟨c,hc,h⟩ := InitialSphere.tangent y v
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv)
    have hh := ((hs (c 0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f:=fun r => (c r).val) 0 h
    simp only [Function.comp_def,he,hc] at hh
    exact hh.unique h
  exact fun v hv w hw h => (hd v hv).symm.trans (h.trans (hd w hw))

theorem cutoff_agree {a b : ℝ} (A : Cutoff (field s) a 0) (B : Cutoff (field s) b 0)
    (ht : t ∈ Icc 0 a) (hb : t ≤ b) (y : Directions n) :
    A.flow 0 t y.val = B.flow 0 t y.val := by
  let A' : Cutoff (field s) t 0 := ⟨A.V,A.K,A.lip,A.tangent,A.smooth,
    fun r hr => A.agrees r ⟨hr.1,hr.2.trans ht.2⟩⟩
  let B' : Cutoff (field s) t 0 := ⟨B.V,B.K,B.lip,B.tangent,B.smooth,
    fun r hr => B.agrees r ⟨hr.1,hr.2.trans hb⟩⟩
  apply A'.compare B'
  intro r hr
  rw [uIcc_of_le ht.1] at hr
  exact ((A.agrees r ⟨hr.1,hr.2.trans ht.2⟩ (A.sphereFlow 0 r y)).trans
    (B.agrees r ⟨hr.1,hr.2.trans hb⟩ (A.sphereFlow 0 r y)).symm).eq_of_nhds

theorem SupportPath.moving (H : SupportPath I s)
    (R a : ℝ → ℝ) (hR : ∀ b, Icc 0 (R b) ⊆ I)
    (ha : ∀ t ∈ I, t ∈ Icc 0 (R (a t)))
    (hl : ∀ t ∈ I, ∀ᶠ r in 𝓝 t,
      a r = a t ∨ r ∈ Icc 0 (R (a t)) ∧ r ≤ R (a r)) :
    Nonempty (MovingLabels I s) := by
  have hs (b : ℝ) (r) (hr : r ∈ Icc 0 (R b)) := H.field_smooth (hR b hr)
  let A (b : ℝ) := Classical.choice (cutoff_exists (field_tangent s) (hs b) 0)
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
    exact (radial_labels n).comp ((A (a t)).labels (hs _) (field_tangent s) (ha _ ht))
  · intro t ht y
    have hg : ContDiffAt ℝ ∞ ((A (a t)).flow 0).uncurry (t,f y.val) := by
      rw [hf]
      exact (A (a t)).smooth_at (hs _) (field_tangent s) (ha _ ht) y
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

theorem SupportPath.finite (H : SupportPath (Icc 0 T) s) :
    Nonempty (MovingLabels (Icc 0 T) s) :=
  H.moving (fun _ => T) (fun _ => 0) (fun _ => Subset.rfl) (fun _ ht => ht)
    (fun _ _ => Eventually.of_forall (fun _ => Or.inl rfl))

theorem SupportPath.infinite (H : SupportPath (Ici 0) s) :
    Nonempty (MovingLabels (Ici 0) s) := by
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

end ParabolicCurvature.Analysis
