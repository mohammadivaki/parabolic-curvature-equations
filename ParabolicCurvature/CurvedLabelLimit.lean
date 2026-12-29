import ParabolicCurvature.CurvedLabelBounds

/-! # Convergence in the initial parametrization of the normal motion -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space InnerProductSpace

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u w : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Motion

variable (P : Motion Z R (Ici 0) u)

/-- The labels of the normal motion converge to a continuous surjection. -/
theorem labels_limit (H : R.LongTime a b u s) (ht : Z.Tilt R) :
    ∃ ξ : Directions n → Directions n,
      Continuous ξ ∧ Function.Surjective ξ ∧ TendstoUniformly P.η ξ atTop := by
  have hh := P.labels_cauchy H ht
  have h (y : Directions n) : CauchySeq (fun t => P.η t y) := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hh ε hε
    exact ⟨N,fun r hr t ht => hN r hr t ht y (mem_univ _)⟩
  choose ξ hξ using fun y => cauchySeq_tendsto_of_complete (h y)
  have hu : TendstoUniformly P.η ξ atTop :=
    tendstoUniformlyOn_univ.mp (hh.tendstoUniformlyOn_of_tendsto (fun y _ => hξ y))
  have hc : Continuous ξ := by
    apply hu.continuous
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h
    apply continuous_induced_rng.mpr
    change Continuous (fun y : Directions n => (P.η t y).val)
    simp_rw [← (P.labels t h).value]
    exact continuous_iff_continuousAt.mpr fun y =>
      ((P.labels t h).smooth y).continuousAt.comp continuous_subtypeVal.continuousAt
  refine ⟨ξ,hc,?_,hu⟩
  intro x
  choose z hz using fun m : ℕ => (P.labels m (mem_Ici.mpr (Nat.cast_nonneg m))).bijective.2 x
  obtain ⟨y,φ,hφ,hy⟩ := CompactSpace.tendsto_subseq z
  have hlim : Tendsto (fun i => (φ i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hu' : TendstoUniformly (fun i => P.η (φ i)) ξ atTop :=
    Metric.tendstoUniformly_iff.mpr fun ε hε =>
      hlim.eventually (Metric.tendstoUniformly_iff.mp hu ε hε)
  exact ⟨y,tendsto_nhds_unique (hu'.tendsto_comp (hc.continuousAt (x:=y)) hy)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hz (φ i)).symm))⟩

private theorem composition_limit {E : Type} [MetricSpace E]
    {g : ℝ → Directions n → E} {h : Directions n → E} {ξ : Directions n → Directions n}
    (hu : TendstoUniformly P.η ξ atTop) (hg : TendstoUniformly g h atTop) (hc : Continuous h) :
    TendstoUniformly (fun t => g t ∘ P.η t) (h ∘ ξ) atTop := by
  have hh := (CompactSpace.uniformContinuous_of_continuous hc).comp_tendstoUniformly hu
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hh (ε/2) (half_pos hε),
    Metric.tendstoUniformly_iff.mp hg (ε/2) (half_pos hε)] with t ht ht' y
  exact lt_of_le_of_lt (dist_triangle _ (h (P.η t y)) _)
    ((add_lt_add (ht y) (ht' (P.η t y))).trans_eq (add_halves ε))

theorem original_limit (H : EvolutionResult Z R u s) (ht : Z.Tilt R) :
    ∃ ξ : Directions n → Directions n, Continuous ξ ∧ Function.Surjective ξ ∧
      TendstoUniformly P.η ξ atTop ∧
      range (fun y => Z.graph s (ξ y).val) = range (fun x : Directions n => Z.graph s x.val) ∧
      TendstoUniformly (fun t (y : Directions n) => P.X t y.val)
        (fun y => Z.graph s (ξ y).val) atTop ∧
      TendstoUniformly (fun t (y : Directions n) => P.N t y.val)
        (fun y => Z.normal s (ξ y).val) atTop := by
  obtain ⟨ξ,hc,hξ,hu⟩ := P.labels_limit H.radial ht
  have hX := uniformly_zero_jet (H.smooth_limit 0)
  have hN := uniformly_zero_jet (H.normal_limit 0)
  have hs := H.radial.stationary
  have h (x : Directions n) := ht.regular (x:=x) hs.smooth (hs.admissible x) (hs.height x)
  refine ⟨ξ,hc,hξ,hu,?_,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨ξ x,rfl⟩
    rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := hξ x
    exact ⟨y,rfl⟩
  · have hh := P.composition_limit hu hX (continuous_iff_continuousAt.mpr fun x =>
      (h x).smooth_graph.continuousAt.comp continuous_subtypeVal.continuousAt)
    refine (tendstoUniformly_congr ?_).mpr hh
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t h₀
    exact funext (P.geometry t h₀).position
  have hn (x : Directions n) : ContDiffAt ℝ ∞ (Z.normal s) x.val := by
    have hh : ContDiffAt ℝ ∞ (fun p : ℝ × Ambient n => s p.2) (0,x.val) :=
      (hs.smooth x).comp (0,x.val) contDiffAt_snd
    exact ((h x).smooth_normal (w:=fun _ => s) (t:=0) hh).comp (f:=fun y => (0,y))
      x.val (contDiffAt_const.prodMk contDiffAt_id)
  have hh := P.composition_limit hu hN (continuous_iff_continuousAt.mpr fun x =>
    (hn x).continuousAt.comp continuous_subtypeVal.continuousAt)
  refine (tendstoUniformly_congr ?_).mpr hh
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t h₀
  exact funext (P.geometry t h₀).normal

end Motion

/-- The embedding and its unit normal converge uniformly in the initial labels.
The image of the limit is the strictly convex stationary graph. -/
theorem EvolutionResult.original_limit (H : EvolutionResult Z R u s) (ht : Z.Tilt R) :
    ∃ (P : Motion Z R (Ici 0) u) (Y N : Directions n → Ambient (n+1)),
      Continuous Y ∧ Continuous N ∧
      range Y = range (fun x : Directions n => Z.graph s x.val) ∧
      TendstoUniformly (fun t (y : Directions n) => P.X t y.val) Y atTop ∧
      TendstoUniformly (fun t (y : Directions n) => P.N t y.val) N atTop := by
  obtain ⟨P,_,_⟩ := H.normal
  obtain ⟨ξ,_,_,_,hr,hX,hN⟩ := P.original_limit H ht
  refine ⟨P,_,_,?_,?_,hr,hX,hN⟩
  · exact hX.continuous (((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
      (P.geometry t ht).embedded.continuous).frequently)
  exact hN.continuous (((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
    continuous_iff_continuousAt.mpr fun y =>
      (P.smooth_normal t ht y).continuousAt.comp
        (f:=fun z : Directions n => (t,z.val))
        (continuous_const.prodMk continuous_subtypeVal).continuousAt).frequently)

end ParabolicCurvature.Analysis.Polar
