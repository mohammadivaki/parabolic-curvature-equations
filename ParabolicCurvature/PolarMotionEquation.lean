import ParabolicCurvature.CurvedEvolve
import ParabolicCurvature.CurvedShapePrincipal

/-! # The radial equation of a competing smooth normal motion -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u v : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {I : Set ℝ} {R : RadialEquation F m}
    {x : Directions n} {Z : Geometry n m a b}

theorem Geometry.chart_injective {r c d : ℝ} (hr : r ∈ Icc a b)
    {k l : Ambient n} (hk : k ∈ Tangent x) (hl : l ∈ Tangent x)
    (he : fderiv ℝ Z.chart (r,x.val) (c,k) = fderiv ℝ Z.chart (r,x.val) (d,l)) :
    c = d ∧ k = l := by
  have hh (e : ℝ) (q : Ambient n) (hq : q ∈ Tangent x) :
      m.σ * c * e + Z.θ r ^ 2 * ⟪k,q⟫ = m.σ * d * e + Z.θ r ^ 2 * ⟪l,q⟫ := by
    rw [← Z.pull r hr x c e k hk q hq,← Z.pull r hr x d e l hl q hq,he]
  have hσ : m.σ ≠ 0 := by cases m <;> norm_num [CurvedLaw.σ]
  constructor
  · have h := hh 1 0 (Tangent x).zero_mem
    simp only [inner_zero_right,mul_zero,add_zero,mul_one] at h
    exact mul_left_cancel₀ hσ h
  · have h := hh 0 (k-l) ((Tangent x).sub_mem hk hl)
    simp only [mul_zero,zero_add] at h
    have hu := mul_left_cancel₀ (pow_ne_zero 2 (Z.positive r hr).ne') h
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (by rw [inner_sub_left,hu,sub_self] :
      ⟪k-l,k-l⟫ = 0))

theorem Geometry.At.time_speed (A : Z.At s x) {c d : ℝ}
    {l : Ambient n} (hl : l ∈ Tangent x)
    (he : fderiv ℝ Z.chart (s x.val,x.val) (c + fderiv ℝ s x.val l,l) =
      (m.σ * d) • Z.normal s x.val) : c = m.σ * (Z.tilt s x.val * d) := by
  have hp := grad_tangent s x
  have hv := A.pos
  have hw := Z.positive _ A.height
  have hr := A.tilt_sq
  unfold Geometry.denom at hr
  rw [Geometry.normal,← map_smul] at he
  simp only [Prod.smul_mk,smul_eq_mul] at he
  obtain ⟨h₁,h₂⟩ := Geometry.chart_injective A.height hl
    ((Tangent x).smul_mem _ ((Tangent x).smul_mem _ hp)) he
  rw [← grad_apply _ _ hl,h₂,real_inner_smul_right,real_inner_smul_right] at h₁
  rw [eq_sub_iff_add_eq.mpr h₁]
  field_simp
  linear_combination -m.σ * d * hr

namespace Motion

theorem smooth_iterates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → Ambient n → E} {y : Ambient n}
    (hs : ContDiffAt ℝ ∞ f.uncurry (t,y)) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Ambient n => iteratedFDeriv ℝ j (f z.1) z.2) (t,y) := by
  induction j generalizing E with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ (Ambient n) E).symm.contDiff.contDiffAt.comp _ hs
  | succ j ih =>
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ j (Ambient n) E).symm.contDiff.contDiffAt.comp _
      (ih (smooth_dx hs))

theorem smooth_slice (hs : SmoothAlong u I) (ht : t ∈ I) : Newton.Smooth (u t) :=
  fun x => (hs t ht x).comp (f:=fun y => (t,y)) x.val (contDiffAt_const.prodMk contDiffAt_id)

theorem speed (P : Motion Z R I u) (hs : SmoothAlong u I) (hz : Z.Tilt R)
    (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t)
    (hr : ∀ x : Directions n, u t x.val ∈ Icc a b)
    (ha : ∀ x : Directions n, data (u t) x.val ∈ R.Ω) (x : Directions n) :
    dt u t x.val = R.G (data (u t) x.val) := by
  obtain ⟨y,hy⟩ := (P.labels t ht).bijective.2 x
  let l := dt P.M t y.val
  have hw : HasDerivAt (fun r => P.M r y.val) l t :=
    has_dt ((P.smooth_labels t ht y).differentiableAt (by simp))
  have hx : P.M t y.val = x.val := ((P.labels t ht).value y).trans (congrArg Subtype.val hy)
  have hl : l ∈ Tangent x := by
    have hc : HasDerivWithinAt (fun r => ‖P.M r y.val‖^2) 0 I t := by
      have hh (r) (hr : r ∈ I) : ‖P.M r y.val‖^2 = (1:ℝ) := by
        rw [(P.labels r hr).value,norm_eq_of_mem_sphere,one_pow]
      exact (hasDerivWithinAt_const _ _ (1:ℝ)).congr hh (hh t ht)
    have h := (hw.norm_sq.hasDerivWithinAt.derivWithin hu).symm.trans (hc.derivWithin hu)
    rw [hx] at h
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((mul_eq_zero.mp h).resolve_left two_ne_zero)
  have hd := (hs t ht x).differentiableAt (by simp)
  have hf : HasFDerivAt u.uncurry (fderiv ℝ u.uncurry (t,x.val)) (t,P.M t y.val) := by
    rw [hx]; exact hd.hasFDerivAt
  have h₁ : HasDerivAt (fun r => u r (P.M r y.val))
      (dt u t x.val + fderiv ℝ (u t) x.val l) t := by
    apply (hf.comp_hasDerivAt (f:=fun r => (r,P.M r y.val)) t ((hasDerivAt_id' t).prodMk hw)).congr_deriv
    change _ = dt u t x.val + dx u t x.val l
    rw [has_dx hd,dt,← map_add]
    simp
  have hc : HasFDerivAt Z.chart (fderiv ℝ Z.chart (u t x.val,x.val))
      (u t (P.M t y.val),P.M t y.val) := by
    rw [hx]
    exact ((Z.smooth _ (hr x) x).differentiableAt (by simp)).hasFDerivAt
  have h₂ := hc.comp_hasDerivAt (f:=fun r => (u r (P.M r y.val),P.M r y.val)) t (h₁.prodMk hw)
  have hX (r : ℝ) (hr : r ∈ I) :
      P.X r y.val = Z.chart (u r (P.M r y.val),P.M r y.val) := by
    rw [(P.geometry _ hr).position,(P.labels r hr).value]
    rfl
  have he := ((h₂.hasDerivWithinAt.congr hX (hX t ht)).derivWithin hu).symm.trans
    ((P.velocity t ht y).hasDerivWithinAt.derivWithin hu)
  rw [(P.geometry t ht).normal,hy] at he
  have A := Geometry.At.of_jet hz (smooth_slice hs ht) (ha x) (hr x)
  rw [A.time_speed hl he,Geometry.At.tilt_eq hz (smooth_slice hs ht) (ha x) (hr x),
    R.equation _ (ha x)]
  rfl

theorem normalize_value (f : Ambient n → ℝ) (x : Directions n) :
    normalize f x.val = f x.val := by rw [normalize,direction_unit]

theorem normalized_smooth (hs : SmoothAlong u I) (ht : t ∈ I)
    {k : Ambient n} (hk : k ∈ offZero n) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Ambient n => normalize (u z.1) z.2) (t,k) := by
  have hn : k ≠ 0 := hk
  have hh : ContDiffAt ℝ ∞ (fun w : Ambient n => (directionOf w).val) k := by
    refine (unit_smooth hn).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hn] with y hy
    simp [directionOf,hy]
  have hw : ContDiffAt ℝ ∞ (fun z : ℝ × Ambient n => (z.1,(directionOf z.2).val)) (t,k) :=
    contDiffAt_fst.prodMk (hh.comp (f:=Prod.snd) (t,k) contDiffAt_snd)
  exact (hs t ht (directionOf k)).comp (f:=fun z : ℝ × Ambient n => (z.1,(directionOf z.2).val))
    _ hw

theorem normalize_data (hs : SmoothAlong u I) (ht : t ∈ I) (x : Directions n) :
    data (normalize (u t)) x.val = data (u t) x.val := by
  have hn : ContDiffAt ℝ ∞ (normalize (u t)) x.val :=
    (normalized_smooth hs ht (offZero_dir x)).comp (f:=fun y => (t,y)) x.val
      (contDiffAt_const.prodMk contDiffAt_id)
  rw [data_eq,data_eq,delta_congr (hn.of_le (by simp))
    ((smooth_slice hs ht x).of_le (by simp)) (normalize_value _)]

theorem normalize_normal (hs : SmoothAlong u I) (ht : t ∈ I) (x : Directions n) :
    Z.normal (normalize (u t)) x.val = Z.normal (u t) x.val := by
  have hg : grad (normalize (u t)) x.val = grad (u t) x.val := by
    rw [← Quadric.gradient_of_data,← Quadric.gradient_of_data,normalize_data hs ht]
  simp only [Geometry.normal,Geometry.tilt,Geometry.denom,normalize_value,hg]

def normalized (P : Motion Z R I u) (hs : SmoothAlong u I) :
    Motion Z R I (fun t => normalize (u t)) where
  M := P.M
  η := P.η
  X := P.X
  N := P.N
  initial := P.initial
  labels := P.labels
  smooth_labels := P.smooth_labels
  smooth := P.smooth
  smooth_normal := P.smooth_normal
  geometry := by
    intro t ht
    have H := P.geometry t ht
    refine ⟨?_,?_,?_,H.embedded,H.immersed,H.spacelike,H.unit,?_,H.orthogonal⟩
    · intro y
      simp only [H.position,Geometry.graph,normalize_value]
    · intro y
      rw [H.normal,normalize_normal hs ht]
    · simpa only [Geometry.graph,normalize_value] using H.image
    · intro y
      rw [normalize_value]
      exact H.oriented y
  velocity := by
    intro t ht y
    rw [normalize_data hs ht]
    exact P.velocity t ht y

theorem flow_normalized (P : Motion Z R I u) (hs : SmoothAlong u I) (hz : Z.Tilt R)
    (hu : UniqueDiffOn ℝ I)
    (hr : ∀ t ∈ I, ∀ x : Directions n, u t x.val ∈ Icc a b)
    (ha : ∀ t ∈ I, ∀ x : Directions n, data (u t) x.val ∈ R.Ω) :
    Flow R.G R.Ω I (fun t => normalize (u t)) := by
  refine ⟨fun t _ y => (normalize_value (u t) (directionOf y)).symm,
    fun t ht k hk => ?_,fun j z h => ?_,fun t ht x => ?_⟩
  · exact ((normalized_smooth hs ht hk).comp (f:=fun y => (t,y)) k
      (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  · exact (smooth_iterates (f:=fun t => normalize (u t))
      (normalized_smooth hs h.1 h.2) j).continuousAt.continuousWithinAt
  · rw [normalize_data hs ht]
    refine ⟨ha t ht x,?_⟩
    simp_rw [normalize_value]
    rw [← P.speed hs hz ht (hu t ht) (hr t ht) (ha t ht) x]
    exact (has_dt ((hs t ht x).differentiableAt (by simp))).hasDerivWithinAt

theorem global_normalized (P : Motion Z R (Ici 0) u) (hs : SmoothAlong u (Ici 0))
    (hz : Z.Tilt R) (hr : ∀ t ∈ Ici 0, ∀ x : Directions n, u t x.val ∈ Icc a b)
    (ha : ∀ t ∈ Ici 0, ∀ x : Directions n, data (u t) x.val ∈ R.Ω) :
    Global R.G R.Ω (fun t => normalize (u t)) := by
  have A := P.flow_normalized hs hz (uniqueDiffOn_Ici 0) hr ha
  intro T _
  refine ⟨fun t ht => A.radial t ht.1,fun t ht => A.spatial t ht.1,
    fun j => (A.joint j).mono (prod_mono Icc_subset_Ici_self (Subset.refl _)),?_⟩
  intro t ht x
  exact ⟨(A.eqn t ht.1 x).1,(A.eqn t ht.1 x).2.mono Icc_subset_Ici_self⟩

theorem global_of_radial (P : Motion Z R (Ici 0) u) (hs : SmoothAlong u (Ici 0))
    (hz : Z.Tilt R) (hr : ∀ t ∈ Ici 0, ∀ x : Directions n, u t x.val ∈ Icc a b)
    (ha : ∀ t ∈ Ici 0, ∀ x : Directions n, data (u t) x.val ∈ R.Ω)
    (hrad : ∀ t ∈ Ici (0:ℝ), ∀ y, u t y = u t (directionOf y).val) :
    Global R.G R.Ω u := by
  intro T hT
  have H := P.global_normalized hs hz hr ha T hT
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : u t = normalize (u t) := funext (hrad _ ht.1)
  refine ⟨fun t ht => hrad _ ht.1,fun t ht => ?_,fun j => ?_,fun t ht x => ?_⟩
  · rw [he t ht]
    exact H.spatial t ht
  · exact (H.joint j).congr (fun z hz => by rw [he z.1 hz.1])
  · refine ⟨ha t ht.1 x,?_⟩
    rw [← P.speed hs hz ht.1 (uniqueDiffOn_Ici 0 t ht.1) (hr t ht.1) (ha t ht.1) x]
    exact (has_dt ((hs t ht.1 x).differentiableAt (by simp))).hasDerivWithinAt

theorem unique_smooth (P : Motion Z R (Ici 0) u) (Q : Motion Z R (Ici 0) v)
    (H : R.LongTime a b u s) (hz : Z.Tilt R)
    (hs : SmoothAlong v (Ici 0)) (h₀ : ∀ x : Directions n, v 0 x.val = m.initial a b)
    (hr : ∀ t ∈ Ici 0, ∀ x : Directions n, v t x.val ∈ Icc a b)
    (ha : ∀ t ∈ Ici 0, ∀ x : Directions n, data (v t) x.val ∈ R.Ω) :
    ∀ t ∈ Ici 0, P.η t = Q.η t ∧ ∀ y : Directions n,
      P.X t y.val = Q.X t y.val ∧ P.N t y.val = Q.N t y.val :=
  P.unique (Q.normalized hs) H (Q.global_normalized hs hz hr ha)
    (funext fun y => h₀ (directionOf y)) hz

theorem unique_finite (P : Motion Z R (Ici 0) u) (Q : Motion Z R (Icc 0 T) v)
    (H : R.LongTime a b u s) (hz : Z.Tilt R) (hT : 0 < T)
    (hs : SmoothAlong v (Icc 0 T)) (h₀ : ∀ x : Directions n, v 0 x.val = m.initial a b)
    (hr : ∀ t ∈ Icc 0 T, ∀ x : Directions n, v t x.val ∈ Icc a b)
    (ha : ∀ t ∈ Icc 0 T, ∀ x : Directions n, data (v t) x.val ∈ R.Ω) :
    ∀ t ∈ Icc 0 T, P.η t = Q.η t ∧ ∀ y : Directions n,
      P.X t y.val = Q.X t y.val ∧ P.N t y.val = Q.N t y.val := by
  have B := Q.flow_normalized hs hz (uniqueDiffOn_Icc hT) hr ha
  have he : u 0 = normalize (v 0) := H.initial.trans (funext fun y => (h₀ (directionOf y)).symm)
  have heq := (H.global T hT).unique B R.domain R.smooth R.elliptic he
  obtain ⟨hl,hp⟩ := P.equal_on (Q.normalized hs) (H.global T hT) hT
    Icc_subset_Ici_self (Subset.refl _) hz (fun t ht => H.height t ht.1) heq
  exact fun t ht => ⟨hl ht,hp t ht⟩

end Motion

theorem EvolutionResult.normal_unique (H : EvolutionResult Z R u s) (hz : Z.Tilt R) :
    ∃ P : Motion Z R (Ici 0) u,
      (∀ y : Directions n, P.X 0 y.val = Z.chart (m.initial a b,y.val)) ∧
      ∀ v, SmoothAlong v (Ici 0) → (∀ x : Directions n, v 0 x.val = m.initial a b) →
        (∀ t ∈ Ici 0, ∀ x : Directions n, v t x.val ∈ Icc a b) →
        (∀ t ∈ Ici 0, ∀ x : Directions n, data (v t) x.val ∈ R.Ω) →
        ∀ Q : Motion Z R (Ici 0) v, ∀ t ∈ Ici 0, P.η t = Q.η t ∧ ∀ y : Directions n,
          P.X t y.val = Q.X t y.val ∧ P.N t y.val = Q.N t y.val := by
  obtain ⟨P,hP,_⟩ := H.normal
  exact ⟨P,hP,fun _ hs h₀ hr ha Q => P.unique_smooth Q H.radial hz hs h₀ hr ha⟩

theorem EvolutionResult.normal_unique_finite (H : EvolutionResult Z R u s) (hz : Z.Tilt R) :
    ∃ P : Motion Z R (Ici 0) u,
      (∀ y : Directions n, P.X 0 y.val = Z.chart (m.initial a b,y.val)) ∧
      ∀ T : ℝ, 0 < T → ∀ v, SmoothAlong v (Icc 0 T) →
        (∀ x : Directions n, v 0 x.val = m.initial a b) →
        (∀ t ∈ Icc 0 T, ∀ x : Directions n, v t x.val ∈ Icc a b) →
        (∀ t ∈ Icc 0 T, ∀ x : Directions n, data (v t) x.val ∈ R.Ω) →
        ∀ Q : Motion Z R (Icc 0 T) v, ∀ t ∈ Icc 0 T, P.η t = Q.η t ∧ ∀ y : Directions n,
          P.X t y.val = Q.X t y.val ∧ P.N t y.val = Q.N t y.val := by
  obtain ⟨P,hP,_⟩ := H.normal
  exact ⟨P,hP,fun _ hT _ hs h₀ hr ha Q => P.unique_finite Q H.radial hz hT hs h₀ hr ha⟩

end ParabolicCurvature.Analysis.Polar
