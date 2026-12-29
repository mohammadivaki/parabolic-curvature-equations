import ParabolicCurvature.RayGraph
import ParabolicCurvature.MovingJets

/-! # Stationarity from the radial speed integral -/
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis
open LabelFlow Continuation

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {x : Directions n}
    {L : Law} {u : ℝ → Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

namespace Ray

variable (B : ℝ → Body n)
    (he : ∀ t, 0 ≤ t → (B t).s = u t) (hs : ∀ t, (B t).Strict)
    (H : Global G Ω u) (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (A : Barriers f a b) (hu : u 0 = fun _ => a)
    (C : Body n) (hC : C.Strict) (hc : Converges u C.s)

include he hs H E hF A hu hC hc

theorem limit_normal (y : Directions n) :
    ∃ z : Directions n, Tendsto (fun t => normal B t y) atTop (𝓝 z) ∧
      directionOf (C.embedding z - 0) = y ∧ 0 < ⟪y.val,z.val⟫ := by
  obtain ⟨r,hr,_⟩ := radius_integral B he hs H E.domain E.smooth E hF A hu y
  have hp : 0 < r := A.inner.trans_le (ge_of_tendsto hr
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ht =>
      (radius_bounds B he hs H E.domain E.smooth E hF A hu ht y).1))
  let v t := normal B t y
  have h (x : Directions n) (hx : MapClusterPt x atTop v) : C.embedding x = r • y.val := by
    let l := comap v (𝓝 x) ⊓ (atTop : Filter ℝ)
    have : l.NeBot := neBot_inf_comap_iff_map'.mpr hx
    have hl : l ≤ atTop := inf_le_right
    have hv : Tendsto v l (𝓝 x) := tendsto_comap.mono_left inf_le_left
    have hj := moving_jet C.smooth hc hl hv
    have hf : Continuous (position (n:=n)) := by unfold position; fun_prop
    have hl' : Tendsto (fun t => (B t).gauss (v t).val) l (𝓝 (C.gauss x.val)) := by
      rw [← data_position]
      refine ((hf.tendsto _).comp hj).congr' ?_
      filter_upwards [(eventually_ge_atTop (0:ℝ)).filter_mono hl] with t ht
      rw [Function.comp_apply,← he t ht,data_position]
    apply tendsto_nhds_unique hl'
    refine ((hr.mono_left hl).smul (tendsto_const_nhds (x:=y.val))).congr' ?_
    exact ((eventually_gt_atTop (0:ℝ)).filter_mono hl).mono fun _ ht =>
      (radius_eq B he hs H E.domain E.smooth ht y).symm
  obtain ⟨z,hz⟩ := (bijective C hC).2 y
  have ht : Tendsto v atTop (𝓝 z) := by
    refine tendsto_nhds_of_unique_mapClusterPt fun x hx => (bijective C hC).1 ?_
    change directionOf (C.embedding x - 0) = _
    rw [h x hx,sub_zero,directionOf_pos_smul hp,hz]
  have heq : C.gauss z.val = r • y.val := h z ht.mapClusterPt
  have hn := C.gauss_normal z
  rw [heq,real_inner_smul_left] at hn
  exact ⟨z,ht,hz,pos_of_mul_pos_right (hn.symm ▸ C.positive z) hp.le⟩

theorem stationary_from_rays (hi : ∀ x : Directions n, data C.s x.val ∈ Ω) :
    Steady G Ω C.s := by
  refine ⟨C.smooth,fun x => ⟨hi x,?_⟩⟩
  let y := directionOf (C.embedding x - 0)
  obtain ⟨z,hz,hxy,ha⟩ := limit_normal B he hs H E hF A hu C hC hc y
  have heq : z = x := (bijective C hC).1 hxy
  subst z
  have hj := moving_jet C.smooth hc le_rfl hz
  have hd : Tendsto (fun t => G (data (u t) (normal B t y).val)) atTop
      (𝓝 (G (data C.s x.val))) :=
    (E.smooth.continuousOn.continuousAt (E.domain.mem_nhds (hi x))).tendsto.comp hj
  have hv : Tendsto (fun t => ⟪y.val,(normal B t y).val⟫) atTop (𝓝 ⟪y.val,x.val⟫) :=
    tendsto_const_nhds.inner ((continuous_subtypeVal.tendsto x).comp hz)
  obtain ⟨_,_,hint,_⟩ := radius_integral B he hs H E.domain E.smooth E hF A hu y
  exact (mul_eq_zero.mp (stationary hint (hd.mul (hv.inv₀ ha.ne')))).resolve_right
    (inv_ne_zero ha.ne')

end Ray
end ParabolicCurvature.Analysis
