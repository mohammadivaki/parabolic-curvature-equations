import ParabolicCurvature.LatitudePower

/-! # The rotational identity of Firey used in Remark 3.10 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

namespace Latitude
open Real MeasureTheory

variable {n k : ℕ} {h d e s ψ : ℝ → ℝ} {x : ℝ}


variable {v w : ℝ → ℝ} {C : ℝ}

def parallel (s v : ℝ → ℝ) (t : ℝ) := s t - v t * tan t

def Z (s v : ℝ → ℝ) (t : ℝ) := s t * cos t - v t * sin t

theorem Z_eq (s v : ℝ → ℝ) (hx : x ∈ I) : Z s v x = parallel s v x * cos x := by
  have hc := (cos_pos hx).ne'
  unfold Z parallel
  rw [tan_eq_sin_div_cos]
  field_simp

theorem Z_derivative (hs : HasDerivAt s (v x) x) (hv : HasDerivAt v (w x) x) :
    HasDerivAt (Z s v) (-(w x+s x)*sin x) x := by
  apply ((hs.fun_mul (hasDerivAt_cos x)).fun_sub
    (hv.fun_mul (hasDerivAt_sin x))).congr_deriv
  ring

/-- The two principal radii are w+s and s−v tan θ, with multiplicities
one and n−1. For σₖ the coefficient C is the binomial coefficient
(n−1 choose k−1). -/
structure Rotational (n k : ℕ) (C : ℝ) (s v w h : ℝ → ℝ) : Prop where
  positive : 0 < C
  degree : 0 < k
  order : k < n
  continuous : ContinuousOn h band
  smooth : ContinuousOn s band
  slope : ContinuousOn v band
  first : ∀ t ∈ I, HasDerivAt s (v t) t
  second : ∀ t ∈ I, HasDerivAt v (w t) t
  convex : ∀ t ∈ I, 0 ≤ w t+s t
  transverse : ∀ t ∈ I, 0 ≤ parallel s v t
  equation : ∀ t ∈ I, h t = C * parallel s v t ^ (k-1) *
    (w t + s t + ((n:ℝ)-k)/k * parallel s v t)

namespace Rotational

def primitive (n k : ℕ) (C : ℝ) (s v : ℝ → ℝ) (t : ℝ) :=
  C/k * cos t^(n-k) * Z s v t ^ k

variable (R : Rotational n k C s v w h)
include R

theorem primitive_deriv (hx : x ∈ I) :
    HasDerivAt (primitive n k C s v) (-density n h x) x := by
  apply ((((hasDerivAt_cos x).fun_pow (n-k)).const_mul (C/k)).fun_mul
    ((Z_derivative (R.first x hx) (R.second x hx)).fun_pow k)).congr_deriv
  unfold density
  rw [Z_eq s v hx,R.equation x hx]
  have hk := R.degree
  have hn := R.order
  have hh : n-1 = (n-k-1)+(k-1)+1 := by omega
  rw [hh,pow_succ,pow_add,show cos x ^ (n-k) = cos x ^ (n-k-1)*cos x by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)],
    show (parallel s v x*cos x)^k =
      (parallel s v x*cos x)^(k-1)*(parallel s v x*cos x) by
        rw [← pow_succ,Nat.sub_add_cancel hk],mul_pow,Nat.cast_sub hn.le]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  field_simp
  ring

theorem moment_value_band (hx : x ∈ band) : moment n h x = primitive n k C s v x := by
  have sub : Icc x (π/2) ⊆ band := Icc_subset_Icc hx.1 le_rfl
  have hz : ContinuousOn (Z s v) band :=
    (R.smooth.mul continuous_cos.continuousOn).sub (R.slope.mul continuous_sin.continuousOn)
  have hc : ContinuousOn (primitive n k C s v) (Icc x (π/2)) :=
    (continuousOn_const.mul (continuous_cos.pow _).continuousOn).mul ((hz.mono sub).pow k)
  have hd : ContinuousOn (density n h) band :=
    (R.continuous.mul (continuous_cos.pow _).continuousOn).mul continuous_sin.continuousOn
  have hi : IntervalIntegrable (fun t => -density n h t) volume x (π/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.2]
    exact (hd.mono sub).neg
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 hc
    (fun t ht => R.primitive_deriv (show t ∈ I from ⟨hx.1.trans_lt ht.1,ht.2⟩)) hi
  have h₀ : primitive n k C s v (π/2) = 0 := by
    simp [primitive,zero_pow (Nat.sub_pos_of_lt R.order).ne']
  rw [intervalIntegral.integral_neg,h₀,zero_sub,neg_inj] at eq
  exact eq

theorem moment_value (hx : x ∈ I) : moment n h x = primitive n k C s v x :=
  R.moment_value_band (Ioo_subset_Icc_self hx)

theorem moment_south : moment n h (-(π/2)) = 0 := by
  rw [R.moment_value_band (left_mem_Icc.mpr (neg_lt_self pi_div_two_pos).le)]
  simp [primitive,zero_pow (Nat.sub_pos_of_lt R.order).ne']

private theorem continuous_moment : ContinuousOn (moment n h) band := by
  have hd : ContinuousOn (density n h) (uIcc (-(π/2)) (π/2)) := by
    rw [uIcc_of_le (neg_lt_self pi_div_two_pos).le]
    exact (R.continuous.mul (continuous_cos.pow _).continuousOn).mul continuous_sin.continuousOn
  unfold band
  rw [← uIcc_of_le (neg_lt_self pi_div_two_pos).le]
  exact intervalIntegral.continuousOn_primitive_interval_left
    (hd.integrableOn_compact isCompact_uIcc)

/-- Firey's condition (ii). The moment increases from zero on the
southern hemisphere and decreases to zero on the northern hemisphere. -/
theorem firey_ii (hp : ∀ t ∈ I, 0 < h t) :
    (∀ t ∈ I, 0 < moment n h t) ∧ moment n h (-(π/2)) = 0 := by
  refine ⟨?_, R.moment_south⟩
  intro t ht
  rcases le_or_gt 0 t with ht₀ | ht₀
  · have hI : Ioo t (π/2) ⊆ I := Ioo_subset_Ioo ht.1.le le_rfl
    obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (moment n h) (fun u => -density n h u) ht.2
      (R.continuous_moment.mono (Icc_subset_Icc ht.1.le le_rfl))
      (fun z hz => moment_derivative n R.continuous (hI hz))
    have hsin := sin_pos_of_pos_of_lt_pi (ht₀.trans_lt hy.1) (hy.2.trans (by linarith [pi_pos]))
    have hh : 0 < -(-density n h y) := by
      rw [neg_neg]
      exact mul_pos (mul_pos (hp _ (hI hy)) (pow_pos (cos_pos (hI hy)) _)) hsin
    rw [he, ← neg_div, div_pos_iff_of_pos_right (sub_pos.mpr ht.2), neg_sub,
      show moment n h (π/2) = 0 by simp [moment], sub_zero] at hh
    exact hh
  have hI : Ioo (-(π/2)) t ⊆ I := Ioo_subset_Ioo le_rfl ht.2.le
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (moment n h) (fun u => -density n h u) ht.1
    (R.continuous_moment.mono (Icc_subset_Icc le_rfl ht.2.le))
    (fun z hz => moment_derivative n R.continuous (hI hz))
  have hsin := sin_neg_of_neg_of_neg_pi_lt (hy.2.trans ht₀) (lt_trans (by linarith [pi_pos]) hy.1)
  have hh : 0 < -density n h y := neg_pos.mpr
    (mul_neg_of_pos_of_neg (mul_pos (hp _ (hI hy)) (pow_pos (cos_pos (hI hy)) _)) hsin)
  rw [he, div_pos_iff_of_pos_right (sub_pos.mpr ht.1), R.moment_south, sub_zero] at hh
  exact hh

private theorem tendsto_south :
    Tendsto h (𝓝[>] (-(π/2))) (𝓝 (h (-(π/2)))) := by
  have ha := neg_lt_self pi_div_two_pos
  exact (R.continuous _ (left_mem_Icc.mpr ha.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT ha)

/-- At the south pole the rotational equation gives the vanishing moment
needed for the right-hand limit of the quotient. -/
theorem moment_limit_south :
    Tendsto (fun t => moment n h t / cos t ^ n) (𝓝[>] (-(π/2))) (𝓝 (h (-(π/2)) / n)) := by
  have hI : Ioo (-(π/2)) 0 ⊆ I := Ioo_subset_Ioo le_rfl pi_div_two_pos.le
  have hi : Ico (-(π/2)) 0 ⊆ band :=
    Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl pi_div_two_pos.le)
  have hsin (t) (ht : t ∈ Ioo (-(π/2)) 0) : sin t < 0 :=
    sin_neg_of_neg_of_neg_pi_lt ht.2 (lt_trans (by linarith [pi_pos]) ht.1)
  have hn := R.degree.trans R.order
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine HasDerivAt.lhopital_zero_right_on_Ico
    (f' := fun t => -density n h t) (g' := fun t => n * cos t ^ (n-1) * -sin t)
    (neg_neg_of_pos pi_div_two_pos) (fun _ ht => moment_derivative n R.continuous (hI ht))
    (fun t _ => (hasDerivAt_cos t).fun_pow n)
    (R.continuous_moment.mono hi) (continuous_cos.pow n).continuousOn ?_
    R.moment_south (by simp [zero_pow hn.ne']) ?_
  · intro t ht
    exact (mul_pos (mul_pos hn' (pow_pos (cos_pos (hI ht)) _)) (neg_pos.mpr (hsin t ht))).ne'
  apply (R.tendsto_south.div_const (n:ℝ)).congr'
  filter_upwards [Ioo_mem_nhdsGT (neg_neg_of_pos pi_div_two_pos)] with t ht
  have hs := (hsin t ht).ne
  have hcos := (cos_pos (hI ht)).ne'
  unfold density
  field_simp

theorem G_limit_south :
    Tendsto (G n k h) (𝓝[>] (-(π/2))) (𝓝 ((k:ℝ) / n * h (-(π/2)))) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast R.degree.trans R.order
  have he : (k:ℝ) / n * h (-(π/2)) =
      h (-(π/2)) - (n - (k:ℝ)) * (h (-(π/2)) / n) := by
    field_simp
    ring
  rw [he]
  unfold G
  simpa only [mul_div_assoc] using
    R.tendsto_south.sub (R.moment_limit_south.const_mul ((n:ℝ)-k))

/-- The continuous extension of G is positive at both poles. -/
theorem G_pole_limits (hp : ∀ t ∈ band, 0 < h t) :
    Tendsto (G n k h) (𝓝[>] (-(π/2))) (𝓝 ((k:ℝ) / n * h (-(π/2)))) ∧
    Tendsto (G n k h) (𝓝[<] (π/2)) (𝓝 ((k:ℝ) / n * h (π/2))) ∧
    0 < (k:ℝ) / n * h (-(π/2)) ∧ 0 < (k:ℝ) / n * h (π/2) := by
  have hn := R.degree.trans R.order
  have hr : 0 < (k:ℝ) / n :=
    div_pos (by exact_mod_cast R.degree) (by exact_mod_cast hn)
  have ha := (neg_lt_self pi_div_two_pos).le
  exact ⟨R.G_limit_south, G_limit k hn R.continuous,
    mul_pos hr (hp _ (left_mem_Icc.mpr ha)), mul_pos hr (hp _ (right_mem_Icc.mpr ha))⟩

theorem identity (hx : x ∈ I) :
    G n k h x = C * parallel s v x ^ (k-1) * (w x+s x) := by
  unfold G
  rw [R.moment_value hx, R.equation x hx]
  unfold primitive
  rw [Z_eq s v hx,mul_pow]
  have hp := cos_pos hx
  have hk := R.degree
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hn := R.order
  rw [show cos x ^ n = cos x ^ (n-k)*cos x ^ k by rw [← pow_add,Nat.sub_add_cancel hn.le],
      show parallel s v x ^ k = parallel s v x ^ (k-1) * parallel s v x by
        rw [← pow_succ,Nat.sub_add_cancel hk]]
  field_simp
  ring

theorem weight (hp : ∀ t ∈ I, 0 < h t) (hx : x ∈ I) :
    0 < C * parallel s v x ^ (k-1) := by
  have hnn := mul_nonneg R.positive.le (pow_nonneg (R.transverse x hx) (k-1))
  apply hnn.lt_of_ne
  intro he
  have h' := R.equation x hx
  rw [← he,zero_mul] at h'
  exact (hp x hx).ne' h'

end Rotational

end Latitude
end ParabolicCurvature
