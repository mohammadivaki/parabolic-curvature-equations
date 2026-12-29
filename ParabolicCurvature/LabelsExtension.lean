module

public import ParabolicCurvature.Parabolic
public import ChristoffelMinkowski.LabelFlowMotion
public import ChristoffelMinkowski.LabelFlowSlab
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Smooth extension of the support across the two ends of the time interval

We use the reflection argument of ChristoffelMinkowski.LabelFlowSlab
to solve the equation for the moving normals. -/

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

open TauCeti.HalfSpaceExtension

def SmoothAlong (s : ℝ → Ambient n → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : Directions n, ContDiffAt ℝ ∞ s.uncurry (t,x.val)

theorem reflect_left (hT : 0 < T)
    (h : ∀ t ∈ Icc 0 T, ∀ x : Directions n, ContDiffWithinAt ℝ ∞ s.uncurry
      (Icc 0 T ×ˢ univ) (t,x.val)) :
    ∃ S, SmoothAlong S (Ico 0 T) ∧ EqOn S s (Ici 0) := by
  obtain ⟨χ,hχ,_,h₁,hc,hsub⟩ := isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_Iio (singleton_subset_iff.mpr (show (0:ℝ) ∈ Iio T from hT))
  let F := fun p : ℝ × Ambient n => χ p.1 * s.uncurry p
  let S := fun t x => if 0 ≤ t then s t x else seeleyExtension F (t,x)
  have he (r : ℝ) (hr : 0 ≤ r) : S r = s r := by simp [S,hr]
  have hs (r : ℝ) (hr : r ∈ Ico 0 T) (u : Directions n) :
      ContDiffAt ℝ ∞ S.uncurry (r,u.val) := by
    rcases hr.1.eq_or_lt with h₀ | h₀
    · subst r
      apply (smooth_reflection (fun t ht => h t (Ico_subset_Icc_self ht) u) hχ hc hsub).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto ((0:ℝ),u.val)).eventually
        (h₁ 0 (mem_singleton _))] with p hp
      change χ p.1 = 1 at hp
      change S p.1 p.2 = seeleyExtension F p
      by_cases h₀ : 0 ≤ p.1
      · rw [he p.1 h₀,seeleyExtension_of_nonneg F h₀]
        simp [F,hp,Function.uncurry]
      · simp only [S,ite_eq_right h₀]
    · have hU : Icc 0 T ×ˢ (univ : Set (Ambient n)) ∈ 𝓝 (r,u.val) :=
        prod_mem_nhds (Icc_mem_nhds h₀ hr.2) univ_mem
      apply ((h r (Ico_subset_Icc_self hr) u).contDiffAt hU).congr_of_eventuallyEq
      filter_upwards [hU] with p hp
      exact congrFun (he p.1 hp.1.1) p.2
  exact ⟨S,hs,fun t ht => he t ht⟩

theorem Flow.extension (A : Flow F Ω (Icc 0 T) u) (hT : 0 < T) (ho : IsOpen Ω)
    (hg : ContDiffOn ℝ ∞ F Ω) :
    ∃ S, SmoothAlong S (Icc 0 T) ∧ EqOn S u (Icc 0 T) := by
  obtain ⟨v,hv,he⟩ := reflect_left hT (A.joint_smooth hT ho hg)
  let Y := fun q : ℝ × Ambient n => (T-q.1,q.2)
  have hy : ContDiff ℝ ∞ Y := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hm : MapsTo Y (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) :=
    fun p hp => ⟨⟨sub_nonneg.mpr hp.1.2,sub_le_self _ hp.1.1⟩,mem_univ _⟩
  let w := fun r => v (T-r)
  have hs (r : ℝ) (hr : r ∈ Icc 0 T) (x : Directions n) :
      ContDiffWithinAt ℝ ∞ w.uncurry (Icc 0 T ×ˢ univ) (r,x.val) := by
    have ht : T-r ∈ Icc 0 T := ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
    have ht' := A.joint_smooth hT ho hg _ ht x
    apply (ht'.comp (s:=Icc 0 T ×ˢ univ) (f:=Y) (r,x.val) hy.contDiffWithinAt hm).congr
    · intro p hp
      exact congrFun (he (show T-p.1 ∈ Ici 0 from sub_nonneg.mpr hp.1.2)) _
    exact congrFun (he ht.1) _
  obtain ⟨z,hz,hz'⟩ := reflect_left hT hs
  let S := fun r => z (T-r)
  have hS (r : ℝ) (hr : r ≤ T) : S r = v r := by
    rw [show S r = z (T-r) from rfl,hz' (show T-r ∈ Ici 0 from sub_nonneg.mpr hr)]
    unfold w
    rw [sub_sub_cancel]
  refine ⟨S,?_,fun t ht => (hS t ht.2).trans (he ht.1)⟩
  intro t ht x
  rcases ht.2.eq_or_lt with ht'|ht'
  · subst t
    have hzT : ContDiffAt ℝ ∞ z.uncurry (Y (T,x.val)) := by
      simp only [Y,sub_self]
      exact hz 0 ⟨le_rfl,hT⟩ x
    exact hzT.comp (T,x.val) hy.contDiffAt
  apply (hv t ⟨ht.1,ht'⟩ x).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (Iio_mem_nhds ht')] with p hp
  exact congrFun (hS _ (le_of_lt hp)) _

theorem Global.extension (A : Global F Ω u) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ F Ω) :
    ∃ S, SmoothAlong S (Ici 0) ∧ EqOn S u (Ici 0) := by
  obtain ⟨S,hS,he⟩ := reflect_left one_pos ((A 1 one_pos).joint_smooth one_pos ho hg)
  refine ⟨S,?_,he⟩
  intro t ht x
  rcases (show 0 ≤ t from ht).eq_or_lt with h|h
  · subst t
    exact hS 0 ⟨le_rfl,one_pos⟩ x
  have hT : 0 < t+1 := by positivity
  have hU : Icc 0 (t+1) ×ˢ (univ : Set (Ambient n)) ∈ 𝓝 (t,x.val) :=
    prod_mem_nhds (Icc_mem_nhds h (lt_add_one _)) univ_mem
  apply (((A _ hT).joint_smooth hT ho hg t ⟨h.le,(lt_add_one _).le⟩ x).contDiffAt hU
    ).congr_of_eventuallyEq
  filter_upwards [hU] with p hp
  exact congrFun (he hp.1.1) _

end ParabolicCurvature.Analysis
