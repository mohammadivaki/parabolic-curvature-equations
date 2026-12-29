import ParabolicCurvature.CurvedChordBound
import ParabolicCurvature.CurvedChordComparison

/-! # The limiting embedding in the initial labels -/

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

theorem altitude_limit (H : R.LongTime a b u s) (A : Path Z R (Ici 0) u w)
    (y : Directions n) (hy : Tendsto (fun t => P.η t y) atTop (𝓝 x)) :
    Tendsto (P.altitude w y) atTop (𝓝 (Z.conformal (s x.val))) := by
  have ha := (uniformly_zero_jet (H.converges 0)).tendsto_comp
    ((H.stationary.smooth x).continuousAt.comp continuous_subtypeVal.continuousAt) hy
  refine ((Z.conformal_smooth (H.stationary.height x)).continuousAt.tendsto.comp ha).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,altitude,Geometry.height,A.agrees ht,(P.labels t ht).value]

/-- Two label trajectories cannot approach the same point. Multiplication by
the exponential of the sum of their signed heights compensates the possible
contraction of a short chord. -/
theorem separate (H : R.LongTime a b u s) (ht : Z.Tilt R)
    {y z : Directions n} (hy : Tendsto (fun t => P.η t y) atTop (𝓝 x))
    (hz : Tendsto (fun t => P.η t z) atTop (𝓝 x)) : y = z := by
  obtain ⟨w,A⟩ := global_path H ht
  have hp (y : Directions n) (h : Tendsto (fun t => P.η t y) atTop (𝓝 x)) :
      Tendsto (fun t => P.M t y.val) atTop (𝓝 x.val) :=
    (continuous_subtypeVal.continuousAt.tendsto.comp h).congr'
      ((eventually_ge_atTop (0:ℝ)).mono fun t ht => ((P.labels t ht).value y).symm)
  obtain ⟨c,M,hc,hM,hb⟩ := Chord.near_limit H ht (hp y hy) (hp z hz)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and hb)
  let C := 2*M/c * m.orientation
  let G := fun r => C * (P.altitude w y r + P.altitude w z r)
  let Q := fun r => Real.exp (G r) * P.chord w y z r
  have hd (r : ℝ) (hr : r ∈ Ici T) :
      DifferentiableAt ℝ Q r ∧ 0 ≤ deriv Q r := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hT r hr
    rw [← A.agrees h₀] at h₁ h₂ h₃
    have hh := P.chord_bound H A h₀ y z hc hM h₁ h₃ h₂
    have he := (P.chord_derivative H A h₀ y z).differentiableAt.hasDerivAt
    have hg : HasDerivAt G (C * (deriv (P.altitude w y) r + deriv (P.altitude w z) r)) r :=
      (((P.conformal_motion H A h₀ y).1.hasDerivAt).add
        (P.conformal_motion H A h₀ z).1.hasDerivAt).const_mul C
    have hq := hg.exp.mul he
    refine ⟨hq.differentiableAt,?_⟩
    rw [show deriv Q r = _ from hq.deriv]
    convert mul_nonneg (Real.exp_pos (G r)).le hh using 1
    unfold C
    ring
  have hm : MonotoneOn Q (Ici T) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) (fun r hr =>
      (hd r hr).1.continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr)).1.differentiableWithinAt)
      (fun r hr => (hd r (interior_subset hr)).2)
  have hlo := P.altitude_limit H A y hy
  have hhi := P.altitude_limit H A z hz
  have hq : Tendsto Q atTop (𝓝 0) := by
    have hl := (((hlo.add hhi).const_mul C).rexp).mul
      ((((hp y hy).sub (hp z hz)).norm.pow 2).add (((hlo.sub hhi).pow 2).const_mul m.σ))
    simpa only [Q,G,chord,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using hl
  have hn : Q T ≤ 0 := ge_of_tendsto hq
    ((eventually_ge_atTop T).mono fun r hr => hm (mem_Ici.mpr le_rfl) hr hr)
  have hu := nonpos_of_mul_nonpos_right hn (Real.exp_pos _)
  obtain ⟨h₀,h₁,_⟩ := hT T le_rfl
  rw [← A.agrees h₀] at h₁
  have hv := nonpos_of_mul_nonpos_right (h₁.trans hu) hc
  have he := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hv (sq_nonneg _))))
  rw [(P.labels T h₀).value,(P.labels T h₀).value] at he
  exact (P.labels T h₀).bijective.1 (Subtype.ext he)

theorem label_embedding (H : EvolutionResult Z R u s) (ht : Z.Tilt R) :
    ∃ ξ : Directions n → Directions n, IsClosedEmbedding ξ ∧ Function.Surjective ξ ∧
      TendstoUniformly P.η ξ atTop ∧
      range (fun y => Z.graph s (ξ y).val) = range (fun x : Directions n => Z.graph s x.val) ∧
      TendstoUniformly (fun t (y : Directions n) => P.X t y.val)
        (fun y => Z.graph s (ξ y).val) atTop ∧
      TendstoUniformly (fun t (y : Directions n) => P.N t y.val)
        (fun y => Z.normal s (ξ y).val) atTop := by
  obtain ⟨ξ,hc,hξ,hu,h⟩ := P.original_limit H ht
  refine ⟨ξ,hc.isClosedEmbedding ?_,hξ,hu,h⟩
  intro y z he
  exact P.separate H.radial ht (hu.tendsto_at y) (he.symm ▸ hu.tendsto_at z)

theorem limit_embedding (H : EvolutionResult Z R u s) (ht : Z.Tilt R) :
    ∃ Y N : Directions n → Ambient (n+1), IsClosedEmbedding Y ∧ Continuous N ∧
      range Y = range (fun x : Directions n => Z.graph s x.val) ∧
      TendstoUniformly (fun t (y : Directions n) => P.X t y.val) Y atTop ∧
      TendstoUniformly (fun t (y : Directions n) => P.N t y.val) N atTop := by
  obtain ⟨ξ,hξ,_,_,hr,hX,hN⟩ := P.label_embedding H ht
  have hc := hX.continuous (((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
      (P.geometry t ht).embedded.continuous).frequently)
  have hn := hN.continuous (((eventually_ge_atTop (0:ℝ)).mono fun t ht =>
    continuous_iff_continuousAt.mpr fun y =>
      (P.smooth_normal t ht y).continuousAt.comp
        (f:=fun z : Directions n => (t,z.val))
        (continuous_const.prodMk continuous_subtypeVal).continuousAt).frequently)
  refine ⟨_,_,hc.isClosedEmbedding ?_,hn,hr,hX,hN⟩
  intro y z he
  exact hξ.injective (Z.injective _ (H.radial.stationary.height (ξ y)) _
    (H.radial.stationary.height (ξ z)) _ _ he)

end Motion

theorem EvolutionResult.limit_embedding (H : EvolutionResult Z R u s) (ht : Z.Tilt R) :
    ∃ (P : Motion Z R (Ici 0) u) (Y N : Directions n → Ambient (n+1)),
      IsClosedEmbedding Y ∧ Continuous N ∧
      range Y = range (fun x : Directions n => Z.graph s x.val) ∧
      TendstoUniformly (fun t (y : Directions n) => P.X t y.val) Y atTop ∧
      TendstoUniformly (fun t (y : Directions n) => P.N t y.val) N atTop := by
  obtain ⟨P,_,_⟩ := H.normal
  exact ⟨P,P.limit_embedding H ht⟩

end ParabolicCurvature.Analysis.Polar
