import ParabolicCurvature.DualSupportBasic

/-! # Joint smoothness of the polar support up to the endpoints -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.DualSupport

open LabelFlow Continuation Space

variable {n : ℕ} {h : Ambient n → ℝ} {x y : Directions n} {u : ℝ → Ambient n → ℝ}
    {I : Set ℝ} {t : ℝ} {v : Ambient n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 650000


private def chartSlice (h : Ambient n → ℝ) : Slice n := by
  classical
  exact {
    X := if c : Continuous (fun x : Directions n => inverseGauss h x.val)
      then ⟨_,c⟩ else 0
    ν := id
    κ := 0
    p := 0
    D := 0
  }

private theorem chartSlice_X (h : Ambient n → ℝ)
    (hc : Continuous (fun x : Directions n => inverseGauss h x.val)) (x : Directions n) :
    (chartSlice h).X x = inverseGauss h x.val := by
  simp [chartSlice,hc]

private theorem continuous_near (H : SupportPath I u) (ht : t ∈ I) :
    ∀ᶠ r in 𝓝 t, Continuous (fun x : Directions n => inverseGauss (u r) x.val) := by
  simp only [continuous_iff_continuousAt,← forall_mem_univ (p := fun x : Directions n =>
    ContinuousAt _ x)]
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro x _
  have hs : ContDiffAt ℝ 1 (G u).uncurry (t,x.val) := (H.smooth_G ht x).of_le (by simp)
  have hc : ContinuousAt (fun z : ℝ × Directions n => (z.1,z.2.val)) (t,x) :=
    continuousAt_fst.prodMk (continuous_subtypeVal.comp continuous_snd).continuousAt
  filter_upwards [hc.tendsto.eventually (hs.eventually (by simp))] with p hp
  exact hp.continuousAt.comp (f:=fun a : Directions n => (p.1,a.val))
    (continuousAt_const.prodMk continuous_subtypeVal.continuousAt)

private theorem regular (H : SupportPath I u) (ht : t ∈ I) :
    Radial.Regular (fun r => chartSlice (u r)) 0 t := by
  obtain ⟨B,hB,hb⟩ := H.model ht
  have he : (chartSlice (u t)).X = B.embedding := by
    ext1 x
    rw [chartSlice_X _ (continuous_near H ht).self_of_nhds,← hB]
    rfl
  refine ⟨⟨G u,?_,H.smooth_G ht⟩,?_,?_,?_,?_⟩
  · filter_upwards [continuous_near H ht] with r hr x using (chartSlice_X _ hr x).symm
  · rw [he]
    exact Ray.immersed B hb
  · change Embedding.Outward (chartSlice (u t)).X id
    rw [he]
    exact B.embedding_outward hb
  · change (0 : Ambient n) ∈ interior (Approximation.body (Embedding.support (chartSlice (u t)).X))
    rw [he]
    exact Ray.interior_zero B hb
  rw [he]
  exact Ray.bijective B hb

theorem smooth_along (hs : SmoothAlong u I) (hj : ∀ t ∈ I, Strict (u t)) :
    SmoothAlong (fun t => dual (u t)) I := by
  have H : SupportPath I u := ⟨hs, fun {r} hr => (hj r hr).model⟩
  intro t ht x
  have hr := regular H ht
  refine ((hr.smooth_radius x).1.inv (hr.positive x).ne').congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto (t,x.val)).eventually (continuous_near H ht)] with p hp
  simp only [Pi.inv_apply,Function.uncurry,Radial.radius,Radial.label,dual,chartSlice_X _ hp,sub_zero]
  rfl

theorem Strict.dual_smooth (H : Strict h) : Newton.Smooth (dual h) := by
  have hs : SmoothAlong (fun _ => h) univ :=
    fun r _ x => (H.smooth x).comp (f:=Prod.snd) (r,x.val) contDiffAt_snd
  have hg := smooth_along hs (fun _ _ => H)
  exact fun x => (hg 0 (mem_univ _) x).comp (f:=fun w => ((0:ℝ),w)) x.val
    (contDiffAt_const.prodMk contDiffAt_id)


end ParabolicCurvature.Analysis.DualSupport
