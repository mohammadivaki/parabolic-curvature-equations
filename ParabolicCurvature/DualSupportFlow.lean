import ParabolicCurvature.DualSupportTime

/-! # The scalar polar equation in the space of smooth flows -/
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


theorem jet_continuous {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F} {x : E}
    (h : ContDiffAt ℝ ∞ f.uncurry (t,x)) (m : ℕ) :
    ContinuousAt (fun p : ℝ × E => iteratedFDeriv ℝ m (f p.1) p.2) (t,x) := by
  induction m generalizing F with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.comp
      h.continuousAt
  | succ m ih =>
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ m E F).symm.continuous.continuousAt.comp
      (ih (smooth_dx h))

theorem radial (h : Ambient n → ℝ) (v : Ambient n) :
    dual h v = dual h (directionOf v).val := by
  rw [dual,dual,direction_unit]

theorem smooth_off_zero (hs : SmoothAlong u I) (hj : ∀ t ∈ I, Strict (u t))
    (ht : t ∈ I) (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun r => dual (u r)).uncurry (t,v) := by
  have ha := angle_smooth hv
  have h := smooth_along hs hj t ht ⟨_,angle_unit hv⟩
  apply (h.comp (f:=fun p : ℝ × Ambient n => (p.1,angle p.2)) (t,v)
    (contDiffAt_fst.prodMk (ha.comp (g:=angle) (f:=Prod.snd) (t,v) contDiffAt_snd))).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually_ne
    (show (t,v).2 ≠ 0 from hv)] with p hp
  exact (dual_scale (u p.1) (inv_pos.mpr (norm_pos_iff.mpr hp)) p.2).symm

theorem flow {G : Point n → ℝ} {Ω : Set (Point n)}
    (hs : SmoothAlong u I) (hj : ∀ t ∈ I, Strict (u t)) (hu : UniqueDiffOn ℝ I)
    (he : ∀ t ∈ I, ∀ x : Directions n,
      let y := ray (u t) x
      data (dual (u t)) y.val ∈ Ω ∧ G (data (dual (u t)) y.val) =
        -(dual (u t) y.val / u t x.val) * dt u t x.val) :
    Flow G Ω I (fun t => dual (u t)) := by
  refine ⟨fun _ _ => radial _,?_,?_,?_⟩
  · intro t ht v hv
    exact ((smooth_off_zero hs hj ht hv).comp (f:=fun z => (t,z)) v
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · rintro m ⟨t,v⟩ ⟨ht,hv⟩
    exact (jet_continuous (smooth_off_zero hs hj ht hv) m).continuousWithinAt
  intro t ht y
  obtain ⟨x,rfl⟩ := (hj t ht).bijective.2 y
  refine ⟨(he t ht x).1,?_⟩
  rw [(he t ht x).2]
  exact time_derivative hs hj ht (hu t ht) x
    (has_dt ((hs t ht x).differentiableAt (by simp))).hasDerivWithinAt


end ParabolicCurvature.Analysis.DualSupport
