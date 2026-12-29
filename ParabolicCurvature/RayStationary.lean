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
    (D : MotionControl G Ω a) (C : Body n) (hC : C.Strict) (hc : Converges u C.s)

include he hs H E in
theorem continuous_normal (y : Directions n) :
    ContinuousOn (fun t => (normal B t y).val) (Ioi 0) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have hr := regular B he hs H E.domain E.smooth ht
  let v (r : ℝ) := normal B r y
  have hv : Tendsto v (𝓝 t) (𝓝 (v t)) := by
    refine tendsto_nhds_of_unique_mapClusterPt fun x hx => ?_
    let l := comap v (𝓝 x) ⊓ (𝓝 t : Filter ℝ)
    have : l.NeBot := neBot_inf_comap_iff_map'.mpr hx
    have hl : l ≤ 𝓝 t := inf_le_right
    have hu : Tendsto v l (𝓝 x) := tendsto_comap.mono_left inf_le_left
    have hX : Tendsto (fun r => (slices B r).X (v r)) l (𝓝 ((slices B t).X x)) := by
      have hp := (hr.smooth.position x).continuousAt.tendsto.comp
        ((tendsto_id.mono_left hl).prodMk_nhds ((continuous_subtypeVal.tendsto x).comp hu))
      simpa only [Function.comp_def,Function.uncurry,Continuation.position_label,id] using hp
    have hρ := (radial_time B he hs H E.domain E.smooth ht y).continuousAt.tendsto
    have hx' : (slices B t).X x = ρ B t y • y.val := by
      apply tendsto_nhds_unique hX
      refine ((hρ.mono_left hl).smul (tendsto_const_nhds (x:=y.val))).congr' ?_
      filter_upwards [hl (lt_mem_nhds (show 0 < t from ht))] with r hr'
      exact (radius_eq B he hs H E.domain E.smooth hr' y).symm
    apply hr.bijective.1
    change directionOf ((slices B t).X x - 0) = directionOf ((slices B t).X (v t) - 0)
    rw [hx',show (slices B t).X (v t) = ρ B t y • y.val from
      radius_eq B he hs H E.domain E.smooth ht y]
  exact (continuous_subtypeVal.tendsto _).comp hv

include he hs H E hF A hu D in
/-- On each fixed ray the integral of the absolute normal speed is
bounded by the integral of the radial speed since 1/v = ⟪y,ν⟫ ≤ 1. -/
theorem normal_integral (y : Directions n) :
    let g (t : ℝ) := G (data (u t) (normal B t y).val)
    IntegrableOn g (Ioi 0) ∧
      (∫ t in Ioi (0:ℝ), |g t|) ≤ ∫ t in Ioi (0:ℝ), speed B G u y t := by
  intro g
  obtain ⟨_,_,hint,_⟩ := radius_integral B he hs H E.domain E.smooth E hF A hu D y
  let z (r : ℝ) := ⟪y.val,(normal B r y).val⟫
  have hz : ContinuousOn z (Ioi 0) :=
    continuousOn_const.inner (continuous_normal B he hs H E y)
  have heq : g =ᵐ[volume.restrict (Ioi 0)] fun t => speed B G u y t * z t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    dsimp only [speed,z,g]
    rw [mul_assoc,inv_mul_cancel₀ (angle_pos B he hs H E.domain E.smooth ht y).ne',mul_one]
  have hm : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    (hint.aestronglyMeasurable.mul (hz.aestronglyMeasurable measurableSet_Ioi)).congr heq.symm
  have hb : ∀ᵐ t ∂volume.restrict (Ioi 0), |g t| ≤ speed B G u y t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have ha := angle_pos B he hs H E.domain E.smooth ht y
    have h₁ := real_inner_le_norm y.val (normal B t y).val
    rw [unit_norm,unit_norm,one_mul] at h₁
    have hg : 0 ≤ g t := (flow_sign D (H (t+1) (by exact add_pos ht one_pos))
      hu (by exact add_pos ht one_pos) (normal B t y)).2 _ ⟨le_of_lt ht,(lt_add_one _).le⟩
    rw [abs_of_nonneg hg]
    exact le_mul_of_one_le_right hg ((one_le_inv₀ ha).mpr h₁)
  have hi : IntegrableOn g (Ioi 0) :=
    hint.mono' hm (by simpa only [Real.norm_eq_abs] using hb)
  exact ⟨hi,integral_mono_ae hi.abs hint hb⟩

include he hs H E hF A hu D hC hc

theorem limit_normal (y : Directions n) :
    ∃ z : Directions n, Tendsto (fun t => normal B t y) atTop (𝓝 z) ∧
      directionOf (C.embedding z - 0) = y ∧ 0 < ⟪y.val,z.val⟫ := by
  obtain ⟨r,hr,_⟩ := radius_integral B he hs H E.domain E.smooth E hF A hu D y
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
  obtain ⟨z,hz,hxy,_⟩ := limit_normal B he hs H E hF A hu D C hC hc y
  have heq : z = x := (bijective C hC).1 hxy
  subst z
  have hj := moving_jet C.smooth hc le_rfl hz
  have hd : Tendsto (fun t => G (data (u t) (normal B t y).val)) atTop
      (𝓝 (G (data C.s x.val))) :=
    (E.smooth.continuousOn.continuousAt (E.domain.mem_nhds (hi x))).tendsto.comp hj
  exact stationary (normal_integral B he hs H E hF A hu D y).1 hd

end Ray
end ParabolicCurvature.Analysis
