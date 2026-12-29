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

theorem moment_value (hx : x ∈ I) : moment n h x = primitive n k C s v x := by
  have sub : Icc x (π/2) ⊆ band := Icc_subset_Icc hx.1.le le_rfl
  have hz : ContinuousOn (Z s v) band :=
    (R.smooth.mul continuous_cos.continuousOn).sub (R.slope.mul continuous_sin.continuousOn)
  have hc : ContinuousOn (primitive n k C s v) (Icc x (π/2)) :=
    (continuousOn_const.mul (continuous_cos.pow _).continuousOn).mul ((hz.mono sub).pow k)
  have hd : ContinuousOn (density n h) band :=
    (R.continuous.mul (continuous_cos.pow _).continuousOn).mul continuous_sin.continuousOn
  have hi : IntervalIntegrable (fun t => -density n h t) volume x (π/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.2.le]
    exact (hd.mono sub).neg
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2.le hc
    (fun t ht => R.primitive_deriv (show t ∈ I from ⟨hx.1.trans ht.1,ht.2⟩)) hi
  have h₀ : primitive n k C s v (π/2) = 0 := by
    simp [primitive,zero_pow (Nat.sub_pos_of_lt R.order).ne']
  rw [intervalIntegral.integral_neg,h₀,zero_sub,neg_inj] at eq
  exact eq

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
