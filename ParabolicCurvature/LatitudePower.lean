import ParabolicCurvature.LatitudePositive

/-! # Completion of the square in Remark 3.10 for p > 1 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

namespace Latitude
open Real MeasureTheory

variable {n k : ℕ} {h d e s ψ : ℝ → ℝ} {x : ℝ}


variable {m : ℝ} {v w : ℝ → ℝ}

def productFirst (m : ℝ) (ψ d s v : ℝ → ℝ) (t : ℝ) :=
  s t ^ m * (d t + m*ψ t*(v t/s t))

def productSecond (m : ℝ) (ψ d e s v w : ℝ → ℝ) (t : ℝ) :=
  s t ^ m * (e t + 2*m*d t*(v t/s t) + m*(m-1)*ψ t*(v t/s t)^2 +
    m*ψ t*(w t/s t))

theorem power_first (m : ℝ) (hs : 0 < s x)
    (hd : HasDerivAt ψ (d x) x) (hv : HasDerivAt s (v x) x) :
    HasDerivAt (fun t => ψ t * s t ^ m) (productFirst m ψ d s v x) x := by
  apply (hd.fun_mul (hv.rpow_const (Or.inl hs.ne'))).congr_deriv
  rw [rpow_sub_one hs.ne']
  unfold productFirst
  ring

theorem power_second (m : ℝ) (hs : 0 < s x)
    (hd : HasDerivAt ψ (d x) x) (hv : HasDerivAt s (v x) x)
    (he : HasDerivAt d (e x) x) (hw : HasDerivAt v (w x) x) :
    HasDerivAt (productFirst m ψ d s v) (productSecond m ψ d e s v w x) x := by
  apply ((hv.rpow_const (p:=m) (Or.inl hs.ne')).fun_mul
    (he.fun_add ((hd.const_mul m).fun_mul (hw.fun_div hv hs.ne')))).congr_deriv
  rw [rpow_sub_one hs.ne']
  unfold productSecond
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem complete_square (hm : 0 ≤ m) (hk : 0 < k) (hs : 0 < s x)
    (hp : 0 < ψ x) (d e v w : ℝ → ℝ) :
    test k (ψ x * s x ^ m) (productFirst m ψ d s v x) (productSecond m ψ d e s v w x) =
    s x ^ m * (test (m+k) (ψ x) (d x) (e x) -
      m / (k*(m+k)*ψ x) * (d x + (m+k)*ψ x*(v x/s x))^2
      + m*ψ x*((w x+s x)/s x)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hh : 0 < m + k := by positivity
  have hj : 0 < s x ^ m := Real.rpow_pos_of_pos hs _
  unfold test productFirst productSecond
  field_simp
  ring

/-- Here m = p − 1. The factor L multiplying the meridional radius
is positive by the rotational identity and positivity of the datum. -/
theorem power_firey {L : ℝ → ℝ} (hn : 0 < n) (hk : 0 < k) (hm : 0 ≤ m)
    (hc : ContinuousOn (fun t => ψ t * s t ^ m) band)
    (hp : ∀ t ∈ band, 0 < ψ t) (hs : ∀ t ∈ band, 0 < s t)
    (hd : ∀ t ∈ I, HasDerivAt ψ (d t) t) (he : ∀ t ∈ I, HasDerivAt d (e t) t)
    (hv : ∀ t ∈ I, HasDerivAt s (v t) t) (hw : ∀ t ∈ I, HasDerivAt v (w t) t)
    (hL : ContinuousOn L I) (hl : ∀ t ∈ I, 0 < L t)
    (hconv : ∀ t ∈ I, 0 ≤ w t + s t)
    (hi : ∀ t ∈ I, G n k (fun y => ψ y * s y ^ m) t = L t * (w t + s t))
    (htest : ∀ t ∈ I, test (m+k) (ψ t) (d t) (e t) ≤ 0) :
    ∀ x ∈ I, 0 < G n k (fun t => ψ t * s t ^ m) x := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hpos (t) (ht : t ∈ band) := mul_pos (hp t ht) (rpow_pos_of_pos (hs t ht) m)
  have hp (t) (ht : t ∈ I) := hp t (Ioo_subset_Icc_self ht)
  have hs (t) (ht : t ∈ I) := hs t (Ioo_subset_Icc_self ht)
  have hj : ContinuousOn s I := fun t ht => (hv t ht).continuousAt.continuousWithinAt
  have hi' : ContinuousOn ψ I := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  let C := fun t => s t ^ m * (m*ψ t) / (s t * L t)
  have hC : ContinuousOn C I :=
    ((hj.rpow_const (fun t ht => Or.inl (hs t ht).ne')).mul
      (continuousOn_const.mul hi')).div (hj.mul hL)
      (fun t ht => (mul_pos (hs t ht) (hl t ht)).ne')
  apply positive hn hk hc hpos
    (fun t ht => power_first m (hs t ht) (hd t ht) (hv t ht))
    (fun t ht => power_second m (hs t ht) (hd t ht) (hv t ht) (he t ht) (hw t ht))
    (fun t ht => by rw [hi t ht]; exact mul_nonneg (hl t ht).le (hconv t ht)) hC
  intro t ht
  rw [complete_square hm hk (hs t ht) (hp t ht),hi t ht]
  have hu := hs t ht
  have hu' := hp t ht
  have hu'' := hl t ht
  have hu₁ : 0 ≤ m / (k*(m+k)*ψ t) * (d t + (m+k)*ψ t*(v t/s t))^2 := by positivity
  calc
    _ ≤ s t ^ m * (m*ψ t*((w t+s t)/s t)) :=
      mul_le_mul_of_nonneg_left (by linarith [htest t ht]) (rpow_pos_of_pos hu _).le
    _ = _ := by unfold C; field_simp

end Latitude
end ParabolicCurvature
