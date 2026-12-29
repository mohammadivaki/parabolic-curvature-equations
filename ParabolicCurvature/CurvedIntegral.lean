import ParabolicCurvature.CurvedRadial

/-! # The radial integral on page 19

For the inverse flow the residual is 1/F − 1/f. It is nonnegative in
both signatures. In Section 5.3 it is f − F and is nonpositive.
The factor σ reverses the direction of radial motion in de Sitter space. -/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


namespace RadialEquation

variable {m : CurvedLaw} {R : RadialEquation F m}

theorem continuous_residual (R : RadialEquation F m) :
    ContinuousOn R.residual R.Ω := by
  have h : ContinuousOn (fun z => m.σ * R.G z / R.v z) R.Ω :=
    (continuousOn_const.mul R.smooth.continuousOn).div R.continuous
      (fun z hz => (R.tilt _ hz).ne')
  apply h.congr
  intro z hz
  have hne := (R.tilt _ hz).ne'
  simp only [R.equation z hz,residual]
  cases m <;> simp [CurvedLaw.σ,mul_div_cancel_left₀ _ hne]

theorem abs_speed {z : Point n} (hz : z ∈ R.Ω) : |R.G z| = R.v z * |R.residual z| := by
  have hσ : |m.σ| = 1 := by cases m <;> norm_num [CurvedLaw.σ]
  rw [R.equation _ hz,abs_mul,hσ,one_mul,abs_mul,abs_of_pos (R.tilt _ hz)]
  rfl

theorem data_continuous (H : Global R.G R.Ω u) (x : Directions n) :
    ContinuousOn (fun t => data (u t) x.val) (Ici 0) := by
  intro t ht
  have hT : 0 < t+1 := add_pos_of_nonneg_of_pos ht one_pos
  have hc : ContinuousOn (fun t => data (u t) x.val) (Icc 0 (t+1)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (H _ hT).dataContinuous.comp (continuous_id.prodMk (continuous_const (y:=x)))
  apply (hc _ ⟨ht,(lt_add_one _).le⟩).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iio (t+1),Iio_mem_nhds (lt_add_one _),fun _ h => ⟨h.2,le_of_lt h.1⟩⟩

theorem data_mem (H : Global R.G R.Ω u) (ht : t ∈ Ici 0) (x : Directions n) :
    data (u t) x.val ∈ R.Ω :=
  ((H _ (add_pos_of_nonneg_of_pos ht one_pos)).eqn _ ⟨ht,(lt_add_one _).le⟩ x).1

theorem sign (A : R.Barriers a b) (H : Global R.G R.Ω u)
    (hu : u 0 = (fun _ => m.initial a b)) : Signed R.G u := by
  apply H.signed R.domain R.smooth R.elliptic
  rw [hu]
  cases m with
  | riemannian | deSitterPower => exact Or.inr A.lower
  | deSitter => exact Or.inl A.upper

theorem residual_sign (A : R.Barriers a b) (H : Global R.G R.Ω u)
    (hu : u 0 = (fun _ => m.initial a b)) (ht : 0 < t) (x : Directions n) :
    match m with
    | .riemannian | .deSitter => 0 ≤ R.residual (data (u t) x.val)
    | .deSitterPower => R.residual (data (u t) x.val) ≤ 0 := by
  have hT : 0 < t+1 := by positivity
  have hD := data_mem H ht.le x
  have hv := R.tilt _ hD
  have he := R.equation _ hD
  have h (c : ℝ) (hc : ∀ y : Directions n, c * R.G (data (fun _ => m.initial a b) y.val) ≤ 0) :
      c * R.G (data (u t) x.val) ≤ 0 :=
    (H _ hT).sign_before R.domain R.smooth R.elliptic (by rw [hu]; exact hc) ht (lt_add_one _) x
  cases m with
  | riemannian =>
    have hh := h (-1) (by simpa [CurvedLaw.initial] using A.lower)
    rw [he] at hh
    exact nonneg_of_mul_nonneg_right (by simpa [CurvedLaw.σ,residual] using hh :
      0 ≤ R.v (data (u t) x.val) * R.residual (data (u t) x.val)) hv
  | deSitter =>
    have hh := h 1 (by simpa [CurvedLaw.initial] using A.upper)
    rw [he] at hh
    exact nonneg_of_mul_nonneg_right (by simpa [CurvedLaw.σ,residual] using hh :
      0 ≤ R.v (data (u t) x.val) * R.residual (data (u t) x.val)) hv
  | deSitterPower =>
    have hh := h (-1) (by simpa [CurvedLaw.initial] using A.lower)
    rw [he] at hh
    exact nonpos_of_mul_nonpos_right (by simpa [CurvedLaw.σ,residual] using hh :
      R.v (data (u t) x.val) * R.residual (data (u t) x.val) ≤ 0) hv

private theorem abs_integral (H : Global R.G R.Ω u) (h : Signed R.G u)
    (x : Directions n) {S : Set ℝ} (hs : MeasurableSet S) (hi : S ⊆ Ioi 0) :
    |∫ r in S, R.G (data (u r) x.val)| =
      ∫ r in S, R.v (data (u r) x.val) * |R.residual (data (u r) x.val)| := by
  rcases h x with h|h
  · rw [abs_of_nonpos (integral_nonpos_of_ae (by
      filter_upwards [ae_restrict_mem hs] with t ht
      exact h _ (hi ht))),← integral_neg]
    apply setIntegral_congr_fun hs
    intro t ht
    exact (abs_of_nonpos (h _ (hi ht))).symm.trans (abs_speed (data_mem H (Ioi_subset_Ici_self (hi ht)) x))
  rw [abs_of_nonneg (integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem hs] with t ht
    exact h _ (hi ht)))]
  apply setIntegral_congr_fun hs
  intro t ht
  exact (abs_of_nonneg (h _ (hi ht))).symm.trans (abs_speed (data_mem H (Ioi_subset_Ici_self (hi ht)) x))

theorem radial_integral (H : Global R.G R.Ω u) (h : Signed R.G u) (ht : 0 ≤ t)
    (x : Directions n) :
    |u t x.val - u 0 x.val| =
      ∫ r in (0:ℝ)..t, R.v (data (u r) x.val) * |R.residual (data (u r) x.val)| := by
  have hc : ContinuousOn (fun r => u r x.val) (Icc 0 t) :=
    (data_continuous H x).fst.snd.fst.mono Icc_subset_Ici_self
  have hd : ContinuousOn (fun r => R.G (data (u r) x.val)) (Icc 0 t) :=
    R.smooth.continuousOn.comp ((data_continuous H x).mono Icc_subset_Ici_self)
      (fun _ hr => data_mem H hr.1 x)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc
      (fun r hr => H.derivative x r hr.1) (hd.intervalIntegrable_of_Icc ht),
      intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
  exact abs_integral H h x measurableSet_Ioc Ioc_subset_Ioi_self

theorem improper_integral (H : Global R.G R.Ω u) (h : Signed R.G u)
    {δ : ℝ} (hd : 0 < δ) (hv : ∀ t ∈ Ici 0, ∀ x : Directions n, δ ≤ R.v (data (u t) x.val))
    (x : Directions n) {l : ℝ} (hl : Tendsto (fun t => u t x.val) atTop (𝓝 l)) :
    IntegrableOn (fun t => R.residual (data (u t) x.val)) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), R.v (data (u t) x.val) * |R.residual (data (u t) x.val)|) =
      |l-u 0 x.val| ∧
    (∫ t in Ioi (0:ℝ), |R.residual (data (u t) x.val)|) ≤ δ⁻¹ * |l-u 0 x.val| := by
  obtain ⟨hg,he⟩ := H.speed_integral h x hl
  have hh (t) (ht : t ∈ Ioi (0:ℝ)) :
      |R.residual (data (u t) x.val)| ≤ δ⁻¹ * |R.G (data (u t) x.val)| := by
    have ht' := Ioi_subset_Ici_self ht
    rw [le_inv_mul_iff₀ hd,abs_speed (data_mem H ht' x)]
    exact mul_le_mul_of_nonneg_right (hv t ht' x) (abs_nonneg _)
  have hc : ContinuousOn (fun t => R.residual (data (u t) x.val)) (Ioi 0) :=
    R.continuous_residual.comp ((data_continuous H x).mono Ioi_subset_Ici_self)
      (fun _ ht => data_mem H (Ioi_subset_Ici_self ht) x)
  have hi : IntegrableOn (fun t => R.residual (data (u t) x.val)) (Ioi 0) := by
    apply (hg.abs.const_mul δ⁻¹).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact hh _ ht
  have hI := abs_integral H h x measurableSet_Ioi Subset.rfl
  rw [he] at hI
  refine ⟨hi,hI.symm,?_⟩
  have hle := setIntegral_mono_on hi.abs (hg.abs.const_mul δ⁻¹) measurableSet_Ioi hh
  rw [integral_const_mul] at hle
  have he' : (∫ t in Ioi (0:ℝ), |R.G (data (u t) x.val)|) = |l-u 0 x.val| := by
    rw [hI]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ ht =>
      abs_speed (data_mem H (Ioi_subset_Ici_self ht) x)
  rwa [he'] at hle

end RadialEquation

end ParabolicCurvature.Analysis
