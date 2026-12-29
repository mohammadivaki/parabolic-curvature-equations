import ParabolicCurvature.LatitudeMinimum

/-! # The integral in Remark 3.10 and its two derivatives -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

namespace Latitude
open Real MeasureTheory

variable {n k : ℕ} {h d e s ψ : ℝ → ℝ} {x : ℝ}


def band := Icc (-(π / 2)) (π / 2)

def density (n : ℕ) (h : ℝ → ℝ) (x : ℝ) :=
  h x * cos x ^ (n-1) * sin x

def moment (n : ℕ) (h : ℝ → ℝ) (x : ℝ) :=
  ∫ t in x..π/2, density n h t

def G (n k : ℕ) (h : ℝ → ℝ) (x : ℝ) :=
  h x - ((n:ℝ)-k) * moment n h x / cos x ^ n

def first (n k : ℕ) (h d : ℝ → ℝ) (x : ℝ) :=
  d x + n * G n k h x * tan x - k * h x * tan x

def second (n k : ℕ) (h d e : ℝ → ℝ) (x : ℝ) :=
  e x + n * first n k h d x * tan x + n * G n k h x * (1 + tan x ^ 2) -
    k * d x * tan x - k * h x * (1 + tan x ^ 2)

theorem moment_derivative (n : ℕ) (hc : ContinuousOn h band) (hx : x ∈ I) :
    HasDerivAt (moment n h) (-(density n h x)) x := by
  have hd : ContinuousOn (density n h) band :=
    (hc.mul (continuous_cos.pow _).continuousOn).mul continuous_sin.continuousOn
  have hi : ContinuousOn (density n h) I := hd.mono Ioo_subset_Icc_self
  have hh : uIcc x (π/2) ⊆ band := by
    rw [uIcc_of_le hx.2.le]
    exact Icc_subset_Icc hx.1.le le_rfl
  exact intervalIntegral.integral_hasDerivAt_left (hd.mono hh).intervalIntegrable
    (hi.stronglyMeasurableAtFilter opened x hx) (hi.continuousAt (opened.mem_nhds hx))

theorem G_derivative (k : ℕ) (hn : 0 < n) (hc : ContinuousOn h band) (hx : x ∈ I)
    (hd : HasDerivAt h (d x) x) :
    HasDerivAt (G n k h) (first n k h d x) x := by
  have hp := (cos_pos hx).ne'
  apply (hd.fun_sub (((moment_derivative n hc hx).const_mul ((n:ℝ)-k)).fun_div
    ((hasDerivAt_cos x).pow n) (pow_ne_zero _ hp))).congr_deriv
  simp only [first,G,density,Pi.pow_apply,tan_eq_sin_div_cos]
  rw [← Nat.sub_add_cancel hn, pow_succ, Nat.add_sub_cancel]
  field_simp
  ring

theorem tan_derivative (hx : x ∈ I) : HasDerivAt tan (1 + tan x ^ 2) x := by
  rw [show tan = fun t => sin t / cos t from funext tan_eq_sin_div_cos]
  have hp := (cos_pos hx).ne'
  apply ((hasDerivAt_sin x).fun_div (hasDerivAt_cos x) hp).congr_deriv
  field_simp
  ring

theorem first_derivative (k : ℕ) (hn : 0 < n) (hc : ContinuousOn h band) (hx : x ∈ I)
    (hd : HasDerivAt h (d x) x) (he : HasDerivAt d (e x) x) :
    HasDerivAt (first n k h d) (second n k h d e x) x := by
  have ht := tan_derivative hx
  apply ((he.fun_add (((G_derivative k hn hc hx hd).const_mul (n:ℝ)).fun_mul ht)).fun_sub
    ((hd.const_mul (k:ℝ)).fun_mul ht)).congr_deriv
  unfold second
  ring

/-- In the display on p. 11 the squared term has denominator k h. -/
theorem square_identity (n : ℕ) (hk : 0 < k) (d e : ℝ → ℝ) (hp : 0 < h x) :
    second n k h d e x - ((n:ℝ)-k)*first n k h d x*tan x =
      (n*((k:ℝ)+1)*tan x^2+n)*G n k h x + e x - k*h x -
      ((k:ℝ)+1)/(k*h x)*(d x + n*G n k h x*tan x - first n k h d x)^2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold second first
  field_simp
  ring

end Latitude
end ParabolicCurvature
