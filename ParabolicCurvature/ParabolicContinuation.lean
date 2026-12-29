module

public import ParabolicCurvature.Analysis.Endpoint
public import ParabolicCurvature.Analysis.Pasting
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Continuation of the general scalar equation on the sphere -/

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

namespace Before

theorem close (H : Before G Ω T u) (hT : 0 < T)
    (hg : ContDiffOn ℝ ∞ G Ω) (B : Bounds Ω (Ico 0 T) u) :
    ∃ w, Flow G Ω (Icc 0 T) w ∧ EqOn w u (Ico 0 T) := by
  obtain ⟨w,he,hj,hr⟩ := H.extend_jets hT hg B
  have hc (x : Directions n) : ContinuousOn (fun t => w t x.val) (Icc 0 T) :=
    hj.joint.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,offZero_dir x⟩)
  have hc' (x : Directions n) : ContinuousOn (fun t => data (w t) x.val) (Icc 0 T) :=
    (mixed_data hj).joint.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,offZero_dir x⟩)
  have hm (x : Directions n) : MapsTo (fun t => data (w t) x.val) (Icc 0 T) Ω := by
    have hh : MapsTo (fun t => data (w t) x.val) (Ico 0 T) B.K := by
      intro t ht
      dsimp only
      rw [he ht]
      exact B.data_mem t ht x
    have hcl := hh.closure_of_continuousOn
      (show ContinuousOn (fun t => data (w t) x.val) (closure (Ico 0 T)) by
        rw [closure_Ico hT.ne]; exact hc' x)
    rw [closure_Ico hT.ne,B.compact.isClosed.closure_eq] at hcl
    exact hcl.mono_right B.inside
  have hd (t) (ht : t ∈ Ico 0 T) (x : Directions n) :
      HasDerivWithinAt (fun r => w r x.val) (G (data (w t) x.val)) (Ico 0 T) t := by
    rw [he ht]
    exact (H.equation ht x).congr (fun _ hq => congrFun (he hq) x.val) (congrFun (he ht) x.val)
  refine ⟨w,⟨fun t _ => hr t,hj.slices,fun m => (hj.jets m).continuousOn,?_⟩,he⟩
  intro t ht x
  refine ⟨hm x ht,?_⟩
  rcases ht.2.eq_or_lt with h|hl
  · subst t
    have hv := hg.continuousOn.comp (hc' x) (hm x)
    have h₀ (s) (hs : s ∈ Ioo 0 T) :=
      (hd s (Ioo_subset_Ico_self hs) x).hasDerivAt (Ico_mem_nhds hs.1 hs.2)
    have hlim : Tendsto (fun s => deriv (fun r => w r x.val) s) (𝓝[<] T)
        (𝓝 (G (data (w T) x.val))) := by
      apply ((hv T ht).tendsto.mono_left
        (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hT))).congr'
      filter_upwards [Ioo_mem_nhdsLT hT] with s hs
      exact (h₀ s hs).deriv.symm
    exact (hasDerivWithinAt_Iic_of_tendsto_deriv
      (fun r hq => (h₀ r hq).differentiableAt.differentiableWithinAt)
      ((hc x T ht).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT hT) hlim).mono Icc_subset_Iic_self
  · apply (hd t ⟨ht.1,hl⟩ x).mono_of_mem_nhdsWithin
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Iio T,Iio_mem_nhds hl,fun _ hq => ⟨hq.2.1,hq.1⟩⟩

theorem extend (H : Before G Ω T u) (hT : 0 < T) (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ G Ω) (he : Parabolic G Ω) (B : Bounds Ω (Ico 0 T) u) :
    ∃ R : ℝ, T < R ∧ ∃ y, EqOn y u (Ico 0 T) ∧ Before G Ω R y := by
  obtain ⟨w,F,hw⟩ := H.close hT hg B
  have hT' : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have hi (x : Directions n) := (F.eqn T hT' x).1
  obtain ⟨r,hr,v,hv,Z⟩ := start ho hg (F.smooth hT') hi (fun x => he _ (hi x))
  have h₀ : v 0 = w T := hv.trans (funext fun y => (F.radial T hT' y).symm)
  obtain ⟨y,hy,hy'⟩ := Flow.paste hT hr F Z h₀
  exact ⟨T+r,lt_add_of_pos_right _ hr,y,(hy'.mono Ico_subset_Icc_self).trans hw,
    fun _ hb => hy.restrict (Icc_subset_Icc_right hb.2.le) (fun _ _ => rfl)⟩

end Before

theorem global_existence (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hs : Newton.Smooth s) (hi : ∀ x : Directions n, data s x.val ∈ Ω)
    (he : Parabolic G Ω)
    (hb : ∀ T : ℝ, 0 < T → ∀ u, u 0 = normalize s → Before G Ω T u →
      Nonempty (Bounds Ω (Ico 0 T) u)) :
    ∃ u : ℝ → Ambient n → ℝ, u 0 = normalize s ∧
      ∀ T : ℝ, 0 < T → Flow G Ω (Icc 0 T) u := by
  obtain ⟨T,hT,w,hw,F⟩ := start ho hg hs hi (fun x => he _ (hi x))
  apply arbitrary_time (fun t y => Flow G Ω (Icc 0 t) y) (normalize s)
    (fun h e => h.restrict Subset.rfl e)
    ⟨T,hT,w,hw,fun _ ht => F.restrict (Icc_subset_Icc_right ht.2.le) (fun _ _ => rfl)⟩
  intro t ht u hu h
  obtain ⟨B⟩ := hb t ht u hu h
  exact Before.extend h ht ho hg he B

end ParabolicCurvature.Analysis
