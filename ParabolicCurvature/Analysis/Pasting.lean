module

public import ParabolicCurvature.ParabolicFlow
public import Mathlib.Order.Zorn

/-! # Concatenation and extension of smooth solutions

The pasting and maximal-chain arguments follow RadiiFlow.Pasting and
RadiiFlow.Maximal. The equation determines all time derivatives at a join.
-/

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

namespace Flow

theorem shift (H : Flow G Ω I u) {a : ℝ} (hm : MapsTo (fun t => t-a) J I)
    (he : ∀ t ∈ J, v t = u (t-a)) : Flow G Ω J v := by
  have hc : Continuous (fun t : ℝ => t-a) := continuous_id.sub continuous_const
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    rw [he t ht]
    exact H.radial _ (hm ht)
  · intro t ht
    rw [he t ht]
    exact H.spatial _ (hm ht)
  · intro m
    apply ((H.joint m).comp ((hc.comp continuous_fst).prodMk continuous_snd).continuousOn
      (show MapsTo (fun q : ℝ × Ambient n => (q.1-a,q.2)) (J ×ˢ offZero n)
        (I ×ˢ offZero n) from fun _ hx => ⟨hm hx.1,hx.2⟩)).congr
    intro q hq
    dsimp only [Function.comp_apply]
    rw [he q.1 hq.1]
  · intro t ht x
    have hh := H.eqn _ (hm ht) x
    rw [he _ ht]
    refine ⟨hh.1,?_⟩
    have hd := hh.2.comp t (((hasDerivAt_id' t).sub_const a).hasDerivWithinAt) hm
    rw [mul_one] at hd
    exact hd.congr (fun _ hr => congrFun (he _ hr) x.val) (congrFun (he _ ht) x.val)

theorem restrict (H : Flow G Ω I u) (h : J ⊆ I) (he : EqOn v u J) : Flow G Ω J v :=
  H.shift (a:=0) (fun _ ht => by dsimp only; rw [sub_zero]; exact h ht)
    (fun t ht => by rw [sub_zero,he ht])

theorem paste (hT : 0 < T) (hR : 0 < R)
    (F : Flow G Ω (Icc 0 T) u) (H : Flow G Ω (Icc 0 R) v) (h0 : v 0 = u T) :
    ∃ y, Flow G Ω (Icc 0 (T+R)) y ∧ EqOn y u (Icc 0 T) := by
  let y := fun t => if t ≤ T then u t else v (t-T)
  have he : EqOn y u (Icc 0 T) := fun _ h => ite_eq_left h.2
  have hl := F.restrict Subset.rfl he
  have hr : Flow G Ω (Icc T (T+R)) y := by
    refine H.shift (a:=T) (fun t ht => ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩) ?_
    intro t ht
    rcases ht.1.eq_or_lt with rfl|h
    · simp [y,h0]
    · exact ite_eq_right h.not_ge
  have hu := Icc_union_Icc_eq_Icc hT.le (le_add_of_nonneg_right hR.le)
  refine ⟨y,?_,he⟩
  rw [← hu]
  refine ⟨fun t ht => ht.elim (hl.radial t) (hr.radial t),
    fun t ht => ht.elim (hl.spatial t) (hr.spatial t),fun m => ?_,?_⟩
  · rw [union_prod]
    intro q hq
    have hq' := hq.elim (fun h => h.2) (fun h => h.2)
    apply ContinuousWithinAt.union
    · by_cases h : q.1 ∈ Icc 0 T
      · exact hl.joint m q ⟨h,hq'⟩
      · apply continuousWithinAt_of_notMem_closure
        rw [closure_prod_eq,isClosed_Icc.closure_eq]
        exact fun hx => h hx.1
    · by_cases h : q.1 ∈ Icc T (T+R)
      · exact hr.joint m q ⟨h,hq'⟩
      · apply continuousWithinAt_of_notMem_closure
        rw [closure_prod_eq,isClosed_Icc.closure_eq]
        exact fun hx => h hx.1
  · intro t ht x
    refine ⟨ht.elim (fun h => (hl.eqn t h x).1) (fun h => (hr.eqn t h x).1),?_⟩
    rw [hu] at ht
    rcases lt_trichotomy t T with h|rfl|h
    · apply ((hl.eqn t ⟨ht.1,h.le⟩ x).2).mono_of_mem_nhdsWithin
      rw [hu,mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio T,Iio_mem_nhds h,fun _ hq => ⟨hq.2.1,le_of_lt hq.1⟩⟩
    · exact (hl.eqn _ ⟨ht.1,le_rfl⟩ x).2.union (hr.eqn _ ⟨le_rfl,ht.2⟩ x).2
    · apply ((hr.eqn t ⟨h.le,ht.2⟩ x).2).mono_of_mem_nhdsWithin
      rw [hu,mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Ioi T,Ioi_mem_nhds h,fun _ hq => ⟨le_of_lt hq.1,hq.2.2⟩⟩

end Flow

/-- Start with a smooth solution. If every finite maximal time can be
passed, there is a solution on the whole half-line. Only compatibility
on overlapping intervals is used here. -/
theorem arbitrary_time {E : Type*} (P : ℝ → (ℝ → E) → Prop) (e : E)
    (congr : ∀ {w y T}, P T w → EqOn y w (Icc 0 T) → P T y)
    (start : ∃ T : ℝ, 0 < T ∧ ∃ w, w 0 = e ∧ ∀ t ∈ Ioo 0 T, P t w)
    (step : ∀ (T : ℝ), 0 < T → ∀ w, w 0 = e → (∀ t ∈ Ioo 0 T, P t w) →
      ∃ (R : ℝ), T < R ∧ ∃ y, EqOn y w (Ico 0 T) ∧ ∀ t ∈ Ioo 0 R, P t y) :
    ∃ z, z 0 = e ∧ ∀ t : ℝ, 0 < t → P t z := by
  classical
  let A := {q : ℝ × (ℝ → E) // 0 < q.1 ∧ q.2 0 = e ∧ ∀ t ∈ Ioo 0 q.1, P t q.2}
  let rel := fun a b : A => ∀ t ∈ Ico 0 a.val.1, t < b.val.1 → a.val.2 t = b.val.2 t
  obtain ⟨T,hT,w,hw,hpw⟩ := start
  let a₀ : A := ⟨(T,w),hT,hw,hpw⟩
  have hc : IsChain rel {a₀} := by
    intro a ha b hb hn
    exact (hn ((mem_singleton_iff.mp ha).trans (mem_singleton_iff.mp hb).symm)).elim
  obtain ⟨M,⟨hc,hm⟩,hs⟩ := hc.exists_maxChain
  have ha₀ : a₀ ∈ M := hs (mem_singleton _)
  let d := fun a : A => a.val.1
  let D := d '' M
  have hD : T ∈ D := ⟨a₀,ha₀,rfl⟩
  have hex (t : ℝ) : ∃ v, ∀ a ∈ M, t ∈ Ico 0 (d a) → v = a.val.2 t := by
    by_cases h : ∃ b ∈ M, t ∈ Ico 0 (d b)
    · obtain ⟨b,hb,ht⟩ := h
      refine ⟨b.val.2 t, fun a ha hat => ?_⟩
      by_cases hba : b = a
      · rw [hba]
      rcases hc hb ha hba with h|h
      · exact h t ht hat.2
      · exact (h t hat ht.2).symm
    · exact ⟨e,fun a ha hat => (h ⟨a,ha,hat⟩).elim⟩
  choose z hz using hex
  have hz₀ : z 0 = e := (hz 0 a₀ ha₀ ⟨le_rfl,hT⟩).trans hw
  have hp (t : ℝ) (ht : 0 < t) (hd : ∃ r ∈ D, t < r) : P t z := by
    obtain ⟨_,⟨a,ha,rfl⟩,hr⟩ := hd
    exact congr (a.prop.2.2 t ⟨ht,hr⟩)
      (fun r hr' => hz r a ha ⟨hr'.1,hr'.2.trans_lt hr⟩)
  refine ⟨z,hz₀,fun t ht => hp t ht ?_⟩
  by_contra! h
  have hb : BddAbove D := ⟨t,h⟩
  have hS := hT.trans_le (le_csSup hb hD)
  obtain ⟨R,hR,y,he,hy⟩ := step (sSup D) hS z hz₀ (fun s hs =>
    hp s hs.1 (exists_lt_of_lt_csSup ⟨T,hD⟩ hs.2))
  let b : A := ⟨(R,y),hS.trans hR,(he (show 0 ∈ Ico 0 (sSup D) from ⟨le_rfl,hS⟩)).trans hz₀,hy⟩
  have hb' : IsChain rel (insert b M) := by
    apply hc.insert
    intro a ha _
    right
    intro r hr _
    exact (hz _ a ha hr).symm.trans (he (show r ∈ Ico 0 (sSup D) from
      ⟨hr.1,hr.2.trans_le (le_csSup hb (show d a ∈ D from ⟨a,ha,rfl⟩))⟩)).symm
  have hmem : b ∈ M := by rw [hm hb' (subset_insert _ _)]; exact mem_insert _ _
  exact hR.not_ge (le_csSup hb (show R ∈ D from ⟨b,hmem,rfl⟩))

end ParabolicCurvature.Analysis
