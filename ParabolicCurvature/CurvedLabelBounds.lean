import ParabolicCurvature.CurvedEvolve
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Angular velocity near the smooth limiting graph -/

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

/-- The angular velocity divided by the radial speed in fixed coordinates. -/
def Geometry.drift (Z : Geometry n m a b) (s : Ambient n → ℝ) (x : Ambient n) :=
  (-m.σ / Z.denom s x) • grad s x

theorem Geometry.angular_drift (Z : Geometry n m a b) (w : ℝ → Ambient n → ℝ)
    (t : ℝ) (x : Ambient n) :
    Z.angular w t x = dt w t x • Z.drift (w t) x := by
  rw [Geometry.angular,Geometry.drift,smul_smul]
  congr 1
  ring

theorem drift_along (H : R.LongTime a b u s) (ht : Z.Tilt R)
    {φ : ℕ → ℝ} (hφ : ∀ i, 0 ≤ φ i) (hlim : Tendsto φ atTop atTop)
    {p : ℕ → Directions n} (hp : Tendsto p atTop (𝓝 x)) :
    Tendsto (fun i => Z.drift (u (φ i)) (p i).val) atTop (𝓝 (Z.drift s x.val)) ∧
    Tendsto (fun i => ‖fderiv ℝ (u (φ i)) (p i).val - fderiv ℝ s (p i).val‖) atTop (𝓝 0) := by
  have hp' : Tendsto (fun i => (p i).val) atTop (𝓝 x.val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp hp
  have A := radial_along H φ hφ hlim _ (fun i => (p i).prop) _ x.prop hp'
  have B := Along.id hp'
  let Q := fun p : Ambient n × (Ambient n →L[ℝ] ℝ) =>
    ⟪p.1,p.1⟫ • ((toDual ℝ (Ambient n)).symm p.2) - p.2 p.1 • p.1
  have hQ : ContDiff ℝ ∞ Q := by
    let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
    exact ((contDiff_fst.inner ℝ contDiff_fst).smul (L.contDiff.comp contDiff_snd)).sub
      ((contDiff_snd.clm_apply contDiff_fst).smul contDiff_fst)
  have hg : Tendsto (fun i => grad (u (φ i)) (p i).val) atTop (𝓝 (grad s x.val)) :=
    ((B.pair A.derivative).comp Q (fun _ => hQ.contDiffAt) hQ.contDiffAt).values
  have hh := ht.regular (x:=x) H.stationary.smooth (H.stationary.admissible x)
    (H.stationary.height x)
  have hd : Tendsto (fun i => Z.denom (u (φ i)) (p i).val) atTop (𝓝 (Z.denom s x.val)) :=
    (((Z.smoothθ _ hh.height).continuousAt.tendsto.comp A.values).pow 2).add
      (tendsto_const_nhds.mul (hg.inner hg))
  refine ⟨(tendsto_const_nhds.div hd hh.spacelike.ne').smul hg,?_⟩
  have hs := ((H.stationary.smooth x).fderiv_right (m:=∞) (by simp)).continuousAt.tendsto.comp hp'
  simpa only [sub_self,norm_zero,Function.comp_apply] using (A.derivative.values.sub hs).norm

theorem drift_bounds (H : R.LongTime a b u s) (ht : Z.Tilt R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, ∀ x : Directions n,
      ‖Z.drift (u t) x.val‖ ≤ C ∧
      ‖fderiv ℝ (u t) x.val - fderiv ℝ s x.val‖ * ‖Z.drift (u t) x.val‖ ≤ 1/2 := by
  by_contra hn
  simp only [eventually_atTop] at hn
  push Not at hn
  choose r hr x hx using fun i : ℕ => hn (i+1) (by positivity) i
  obtain ⟨y,φ,hφ,hp⟩ := CompactSpace.tendsto_subseq x
  have hlim := (tendsto_atTop_mono hr tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  obtain ⟨hd,hf⟩ := drift_along H ht (φ:=r ∘ φ)
    (fun i => (Nat.cast_nonneg _).trans (hr (φ i))) hlim hp
  have hd' := hd.norm
  have hsmall := hf.mul hd'
  rw [zero_mul] at hsmall
  have hc : Tendsto (fun i => (φ i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hb := hd'.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨i,⟨hi,hj⟩,hi'⟩ := ((hb.and (hc.eventually (eventually_ge_atTop (‖Z.drift s y.val‖ + 1)))).and
    (hsmall.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)))).exists
  exact (hx (φ i) (hi.le.trans hj)).not_ge hi'.le

private theorem distance_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, DifferentiableAt ℝ g t ∧ DifferentiableAt ℝ h t ∧
      ‖deriv g t‖ ≤ deriv h t) : dist (g b) (g a) ≤ h b - h a := by
  rw [dist_eq_norm]
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f:=fun t => g t - g a) (f':=deriv g)
    (fun t ht => ((hd t ht).1.continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun t ht => ((hd t (Ico_subset_Icc_self ht)).1.hasDerivAt.sub_const _).hasDerivWithinAt)
    (B:=fun t => h t - h a) (B':=deriv h) (by simp)
    (fun t ht => ((hd t ht).2.1.continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun t ht => ((hd t (Ico_subset_Icc_self ht)).2.1.hasDerivAt.sub_const _).hasDerivWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).2.2) (right_mem_Icc.mpr hab)

theorem uniformly_zero_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → Ambient n → E} {h : Ambient n → E}
    (hu : TendstoUniformlyOn (fun t => iteratedFDeriv ℝ 0 (g t))
      (iteratedFDeriv ℝ 0 h) atTop (sphere (0 : Ambient n) 1)) :
    TendstoUniformly (fun t (x : Directions n) => g t x.val)
      (fun x : Directions n => h x.val) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with t ht x
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,dist_eq_norm,← map_sub,
    LinearIsometryEquiv.norm_map]
    using ht x.val x.prop

theorem global_path (H : R.LongTime a b u s) (ht : Z.Tilt R) :
    ∃ w, Path Z R (Ici 0) u w := by
  obtain ⟨w,hw,he⟩ := H.global.extension R.domain R.smooth
  refine ⟨w,hw,he,H.height,fun _ hs => RadialEquation.data_mem H.global hs,ht,?_⟩
  intro t hs
  have hT : 0 < t+1 := add_pos_of_nonneg_of_pos hs one_pos
  exact (H.global _ hT).extension_speed hT (he.mono Icc_subset_Ici_self)
    (fun r hr => hw r hr.1) t ⟨hs,(lt_add_one _).le⟩

namespace Motion

variable (P : Motion Z R (Ici 0) u)

theorem label_velocity (A : Path Z R (Ici 0) u w) (ht : 0 ≤ t) (y : Directions n) :
    HasDerivAt (fun r => P.M r y.val)
      (dt w t (P.η t y).val • Z.drift (w t) (P.η t y).val) t := by
  have hT : 0 < t+1 := add_pos_of_nonneg_of_pos ht one_pos
  have B : Path Z R (Icc 0 (t+1)) u w :=
    ⟨fun r hr => A.smooth r hr.1,A.agrees.mono Icc_subset_Ici_self,fun r hr => A.height r hr.1,
      fun r hr => A.admissible r hr.1,A.tilt,fun r hr => A.speed r hr.1⟩
  rw [← Z.angular_drift]
  exact P.trajectory hT Icc_subset_Ici_self B ⟨ht,(lt_add_one _).le⟩ y

/-- The signed radial displacement from the limit, evaluated in the moving label. -/
def gap (w : ℝ → Ambient n → ℝ) (s : Ambient n → ℝ) (y : Directions n) (t : ℝ) :=
  m.orientation * (w t (P.M t y.val) - s (P.M t y.val))

theorem gap_derivative (A : Path Z R (Ici 0) u w) (hs : Newton.Smooth s)
    (ht : 0 ≤ t) (y : Directions n) :
    let x := (P.η t y).val
    HasDerivAt (P.gap w s y)
      (m.orientation * dt w t x *
        (1 + (fderiv ℝ (w t) x - fderiv ℝ s x) (Z.drift (w t) x))) t := by
  intro x
  have he : P.M t y.val = x := (P.labels t ht).value y
  have hγ := P.label_velocity A ht y
  have hd : DifferentiableAt ℝ w.uncurry (t,x) :=
    (A.smooth t ht (P.η t y)).differentiableAt (by simp)
  have hw : HasFDerivAt w.uncurry (fderiv ℝ w.uncurry (t,x)) (t,P.M t y.val) := by
    rw [he]; exact hd.hasFDerivAt
  have h₁ : HasDerivAt (fun r => w r (P.M r y.val))
      (dt w t x + dx w t x (dt w t x • Z.drift (w t) x)) t := by
    apply (hw.comp_hasDerivAt (f:=fun r => (r,P.M r y.val)) t
      ((hasDerivAt_id' t).prodMk hγ)).congr_deriv
    rw [has_dx hd,dt,← map_add]
    simp [x]
  have h₂ : HasFDerivAt s (fderiv ℝ s x) (P.M t y.val) := by
    rw [he]
    exact ((hs (P.η t y)).differentiableAt (by simp)).hasFDerivAt
  apply ((h₁.sub (h₂.comp_hasDerivAt t hγ)).const_mul m.orientation).congr_deriv
  simp only [dx,x,map_smul,smul_eq_mul,FunLike.coe_sub,Pi.sub_apply]
  ring

theorem label_speed_bound (H : R.LongTime a b u s) (A : Path Z R (Ici 0) u w)
    (ht : 0 ≤ t) {C : ℝ} (hc : 0 < C) (y : Directions n)
    (hb : ∀ x : Directions n, ‖Z.drift (u t) x.val‖ ≤ C ∧
      ‖fderiv ℝ (u t) x.val - fderiv ℝ s x.val‖ * ‖Z.drift (u t) x.val‖ ≤ 1/2) :
    ‖deriv (fun r => P.M r y.val) t‖ ≤ 2 * C * deriv (P.gap w s y) t := by
  let x := P.η t y
  have ho : 0 ≤ m.orientation * dt w t x.val := by
    have hg := ((has_dt ((A.smooth t ht x).differentiableAt (by simp))).const_mul
      m.orientation).hasDerivWithinAt (s:=Ici 0)
    have hm : MonotoneOn (fun r => m.orientation * w r x.val) (Ici 0) := by
      intro r hr t ht hrt
      dsimp only
      rw [A.agrees hr,A.agrees ht]
      exact H.monotone x hr ht hrt
    rw [← hg.derivWithin (uniqueDiffOn_Ici _ _ ht)]
    exact hm.derivWithin_nonneg
  have hnorm : ‖dt w t x.val‖ = m.orientation * dt w t x.val := by
    have hσ : ‖m.orientation‖ = 1 := by cases m <;> simp [CurvedLaw.orientation]
    simpa only [norm_mul,hσ,one_mul] using
      (show ‖m.orientation * dt w t x.val‖ = _ from Real.norm_of_nonneg ho)
  have hd : -(1/2:ℝ) ≤
      (fderiv ℝ (u t) x.val - fderiv ℝ s x.val) (Z.drift (u t) x.val) := by
    apply (abs_le.mp _).1
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (hb x).2
  rw [(P.label_velocity A ht y).deriv,(P.gap_derivative A H.stationary.smooth ht y).deriv,
    norm_smul,hnorm,A.agrees ht]
  apply (mul_le_mul_of_nonneg_left (hb x).1 ho).trans
  change _ ≤ 2*C * (m.orientation * dt w t x.val * (1 + _))
  have hi := mul_le_mul_of_nonneg_left hd (mul_nonneg hc.le ho)
  dsimp only [x] at hi ⊢
  linarith only [hi]

theorem labels_cauchy (H : R.LongTime a b u s) (ht : Z.Tilt R) :
    UniformCauchySeqOn P.η atTop univ := by
  obtain ⟨w,A⟩ := global_path H ht
  obtain ⟨C,hC,hb⟩ := drift_bounds H ht
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  let δ := ε / (4 * C)
  have hδ : 0 < δ := by unfold δ; positivity
  have he := Metric.tendstoUniformly_iff.mp (uniformly_zero_jet (H.converges 0)) δ hδ
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and (hb.and he))
  have hg (y : Directions n) (r : ℝ) (hr : T ≤ r) : |P.gap w s y r| < δ := by
    have ho : |m.orientation| = 1 := by cases m <;> simp [CurvedLaw.orientation]
    rw [gap,abs_mul,ho,one_mul,(P.labels r (hT r hr).1).value,A.agrees (hT r hr).1,
      abs_sub_comm,← Real.dist_eq]
    exact (hT r hr).2.2 _
  have aux (y : Directions n) (r t : ℝ) (hr : T ≤ r) (hrt : r ≤ t) :
      dist (P.η t y) (P.η r y) < ε := by
    have h₁ := (hT r hr).1
    have h₂ := (hT t (hr.trans hrt)).1
    change dist (P.η t y).val (P.η r y).val < _
    rw [← (P.labels t h₂).value,← (P.labels r h₁).value]
    refine lt_of_le_of_lt (distance_bound (g:=fun t => P.M t y.val)
      (h:=fun t => 2 * C * P.gap w s y t) hrt ?_) ?_
    · intro v hv
      have h := hT v (hr.trans hv.1)
      have hd := (P.gap_derivative A H.stationary.smooth h.1 y)
      refine ⟨(P.label_velocity A h.1 y).differentiableAt,
        (hd.const_mul _).differentiableAt,?_⟩
      rw [deriv_const_mul _ hd.differentiableAt]
      exact P.label_speed_bound H A h.1 hC y h.2.1
    · have hdiff : P.gap w s y t - P.gap w s y r < δ + δ :=
        sub_lt_iff_lt_add.mpr (by linarith only [(abs_lt.mp (hg y r hr)).1,
          (abs_lt.mp (hg y t (hr.trans hrt))).2])
      rw [← mul_sub]
      exact (mul_lt_mul_of_pos_left hdiff (by positivity : 0 < 2 * C)).trans_eq
        (by unfold δ; field_simp; ring)
  refine ⟨T,fun r hr t ht y _ => ?_⟩
  rcases le_total t r with h|h
  · exact aux y t r ht h
  rw [dist_comm]
  exact aux y r t hr h

end Motion

end ParabolicCurvature.Analysis.Polar
