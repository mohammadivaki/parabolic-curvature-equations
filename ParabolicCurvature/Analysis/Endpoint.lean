module

public import ParabolicCurvature.ParabolicFlow
public import ParabolicCurvature.Analysis.Compact

/-! # Extension of a smooth trajectory to a finite endpoint -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime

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

/-- A compact subset of admissible jets and bounds on spatial derivatives
on one fixed neighborhood of the sphere. -/
structure Bounds (Ω : Set (Point n)) (I : Set ℝ) (u : ℝ → Ambient n → ℝ) where
  K : Set (Point n)
  compact : IsCompact K
  inside : K ⊆ Ω
  data_mem : ∀ t ∈ I, ∀ x : Directions n, data (u t) x.val ∈ K
  neighborhood : Set (Ambient n)
  isOpen : IsOpen neighborhood
  contains : sphere (0:Ambient n) 1 ⊆ neighborhood
  avoids : neighborhood ⊆ offZero n
  C : ℕ → ℝ
  derivatives : ∀ m t, t ∈ I → ∀ x ∈ neighborhood,
    ‖iteratedFDeriv ℝ m (u t) x‖ ≤ C m

def Before (G : Point n → ℝ) (Ω : Set (Point n)) (T : ℝ) (u : ℝ → Ambient n → ℝ) : Prop :=
  ∀ b ∈ Ioo 0 T, Flow G Ω (Icc 0 b) u

namespace Before

variable (H : Before G Ω T u)
include H

theorem at_time {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ b ∈ Ioo 0 T, t < b ∧ Flow G Ω (Icc 0 b) u := by
  obtain ⟨b,hb,hb'⟩ := exists_between ht.2
  exact ⟨b,⟨ht.1.trans_lt hb,hb'⟩,hb,H _ ⟨ht.1.trans_lt hb,hb'⟩⟩

theorem spatial {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiffOn ℝ ∞ (u t) (offZero n) := by
  obtain ⟨_,_,hb,h⟩ := H.at_time ht
  exact h.spatial t ⟨ht.1,hb.le⟩

theorem radial {t : ℝ} (ht : t ∈ Ico 0 T) (x : Ambient n) :
    u t x = u t (directionOf x).val := by
  obtain ⟨_,_,hb,h⟩ := H.at_time ht
  exact h.radial t ⟨ht.1,hb.le⟩ x

theorem equation {t : ℝ} (ht : t ∈ Ico 0 T) (x : Directions n) :
    HasDerivWithinAt (fun r => u r x.val) (G (data (u t) x.val)) (Ico 0 T) t := by
  obtain ⟨b,_,hb,h⟩ := H.at_time ht
  apply (h.eqn t ⟨ht.1,hb.le⟩ x).2.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iio b,Iio_mem_nhds hb,fun _ hq => ⟨hq.2.1,le_of_lt hq.1⟩⟩

theorem extend_values (hg : ContDiffOn ℝ ∞ G Ω) (B : Bounds Ω (Ico 0 T) u) :
    ∃ w : ℝ → Ambient n → ℝ, EqOn w u (Ico 0 T) ∧
      (∀ y, Continuous (fun t => w t y)) ∧ ∀ t y, w t y = w t (directionOf y).val := by
  obtain ⟨M,hM⟩ := B.compact.exists_bound_of_continuousOn (hg.continuousOn.mono B.inside)
  have hl (x : Directions n) : LipschitzOnWith M.toNNReal (fun t => u t x.val) (Ico 0 T) := by
    refine (convex_Ico 0 T).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun _ ht => H.equation ht x) (fun t ht => ?_)
    apply NNReal.coe_le_coe.mp
    rw [coe_nnNorm]
    exact (hM _ (B.data_mem t ht x)).trans (Real.le_coe_toNNReal _)
  choose f hf he using fun x => (hl x).extend_real
  refine ⟨fun t y => f (directionOf y) t,?_,fun y => (hf _).continuous,?_⟩
  · intro t ht
    funext y
    exact (he _ ht).symm.trans (H.radial ht y).symm
  · intro t y
    dsimp only
    rw [direction_unit]

theorem extend_jets (hT : 0 < T) (hg : ContDiffOn ℝ ∞ G Ω) (B : Bounds Ω (Ico 0 T) u) :
    ∃ w : ℝ → Ambient n → ℝ, EqOn w u (Ico 0 T) ∧ Mixed 0 T (offZero n) w ∧
      ∀ t y, w t y = w t (directionOf y).val := by
  obtain ⟨w,he,hc,hr⟩ := H.extend_values hg B
  obtain ⟨K,hK,hs,hu⟩ := exists_compact_between (isCompact_sphere _ _) B.isOpen B.contains
  obtain ⟨hd,hj⟩ := continuous_at_end (f:=w) (D:=Ico 0 T) (M:=B.C)
    B.isOpen hK hu (fun x _ => hc x)
    (fun t ht => by rw [he ht]; exact (H.spatial ht).mono B.avoids)
    (fun m t ht => by rw [he ht]; exact B.derivatives m t ht)
  rw [closure_Ico hT.ne] at hd hj
  have hh : Mixed 0 T (interior K) w := by
    refine ⟨isOpen_interior,hd,fun m => ?_⟩
    rw [WithTop.coe_zero,contDiffOn_zero]
    exact hj m
  have h' := hh.precomp (offZero_open n) (unit_on n) (fun _ hx => hs (unit_mem hx))
  have heq (t) (x : Ambient n) (hx : x ∈ offZero n) : w t x = w t (unit x) := by
    rw [hr t x,show unit x = (directionOf x).val by simp [directionOf,show x ≠ 0 from hx]]
  refine ⟨w,he,⟨offZero_open n,fun t ht => (h'.slices t ht).congr (heq t),?_⟩,hr⟩
  intro m
  apply (h'.jets m).congr
  intro q hq
  have e : w q.1 =ᶠ[𝓝 q.2] fun x => w q.1 (unit x) :=
    Filter.mem_of_superset ((offZero_open n).mem_nhds hq.2) (heq _)
  exact (e.iteratedFDeriv ℝ m).eq_of_nhds

end Before

end ParabolicCurvature.Analysis
