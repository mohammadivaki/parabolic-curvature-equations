import ParabolicCurvature.LatitudeIntegral
import Mathlib.Analysis.Calculus.LHopital

/-! # The maximum principle argument in Remark 3.10 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

namespace Latitude
open Real MeasureTheory

variable {n k : ℕ} {h d e s ψ : ℝ → ℝ} {x : ℝ}


private theorem tendsto_north (hc : ContinuousOn h band) :
    Tendsto h (𝓝[<] (π/2)) (𝓝 (h (π/2))) := by
  have ha := neg_lt_self pi_div_two_pos
  exact (hc _ (right_mem_Icc.mpr ha.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT ha)

/-- At the north pole both the moment and cosⁿ vanish. The quotient of
their derivatives on the open northern hemisphere is h/n. -/
theorem moment_limit (hn : 0 < n) (hc : ContinuousOn h band) :
    Tendsto (fun t => moment n h t / cos t ^ n) (𝓝[<] (π/2)) (𝓝 (h (π/2) / n)) := by
  have hI : Ioo (0:ℝ) (π/2) ⊆ I := Ioo_subset_Ioo (neg_nonpos.mpr pi_div_two_pos.le) le_rfl
  have hi : ContinuousOn (density n h) (uIcc 0 (π/2)) := by
    rw [uIcc_of_le pi_div_two_pos.le]
    exact ((hc.mul (continuous_cos.pow _).continuousOn).mul continuous_sin.continuousOn).mono
      (Icc_subset_Icc (neg_nonpos.mpr pi_div_two_pos.le) le_rfl)
  have hm : ContinuousOn (moment n h) (Icc 0 (π/2)) := by
    rw [← uIcc_of_le pi_div_two_pos.le]
    exact intervalIntegral.continuousOn_primitive_interval_left
      (hi.integrableOn_compact isCompact_uIcc)
  have hsin (t) (ht : t ∈ Ioo (0:ℝ) (π/2)) : 0 < sin t :=
    sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [pi_pos]))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  refine HasDerivAt.lhopital_zero_left_on_Ioc
    (f' := fun t => -density n h t) (g' := fun t => n * cos t ^ (n-1) * -sin t)
    pi_div_two_pos (fun _ ht => moment_derivative n hc (hI ht))
    (fun t _ => (hasDerivAt_cos t).fun_pow n)
    (hm.mono Ioc_subset_Icc_self) (continuous_cos.pow n).continuousOn ?_
    (by simp [moment]) (by simp [zero_pow hn.ne']) ?_
  · intro t ht
    exact mul_ne_zero (mul_pos hn' (pow_pos (cos_pos (hI ht)) _)).ne'
      (neg_ne_zero.mpr (hsin t ht).ne')
  apply ((tendsto_north hc).div_const (n:ℝ)).congr'
  filter_upwards [Ioo_mem_nhdsLT pi_div_two_pos] with t ht
  have hs := (hsin t ht).ne'
  have hcos := (cos_pos (hI ht)).ne'
  unfold density
  field_simp

/-- The continuous extension of G at the north pole. -/
theorem G_limit (k : ℕ) (hn : 0 < n) (hc : ContinuousOn h band) :
    Tendsto (G n k h) (𝓝[<] (π/2)) (𝓝 ((k:ℝ) / n * h (π/2))) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : (k:ℝ) / n * h (π/2) = h (π/2) - (n - (k:ℝ)) * (h (π/2) / n) := by
    field_simp
    ring
  rw [he]
  unfold G
  simpa only [mul_div_assoc] using
    (tendsto_north hc).sub ((moment_limit hn hc).const_mul ((n:ℝ)-k))

theorem excludes_zero (hn : 0 < n) (hk : 0 < k)
    (hc : ContinuousOn h band) (hp : 0 < h (π/2))
    (hx : x ∈ I) (hz : ∀ t ∈ I, x ≤ t → G n k h t = 0) : False := by
  have hu : 0 < (k:ℝ) / n * h (π/2) := by positivity
  obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx.2)).and
    ((G_limit k hn hc).eventually (lt_mem_nhds hu))).exists
  exact ht'.ne' (hz t ⟨hx.1.trans ht.1,ht.2⟩ ht.1.le)

def test (k : ℝ) (h d e : ℝ) :=
  e - (k+1)/(k*h)*d^2 - k*h

theorem positive {C : ℝ → ℝ} (hn : 0 < n) (hk : 0 < k)
    (hc : ContinuousOn h band) (hp : ∀ t ∈ band, 0 < h t)
    (hd : ∀ t ∈ I, HasDerivAt h (d t) t) (he : ∀ t ∈ I, HasDerivAt d (e t) t)
    (hnn : ∀ t ∈ I, 0 ≤ G n k h t)
    (hC : ContinuousOn C I)
    (htest : ∀ t ∈ I, test k (h t) (d t) (e t) ≤ C t * G n k h t) :
    ∀ x ∈ I, 0 < G n k h x := by
  have htop : 0 < h (π/2) := hp _ (right_mem_Icc.mpr (neg_lt_self pi_div_two_pos).le)
  have hp (t) (ht : t ∈ I) := hp t (Ioo_subset_Icc_self ht)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let R := fun t => ((k:ℝ)+1)/(k*h t) *
    (2*d t+n*G n k h t*tan t-first n k h d t)
  let A := fun t => n*((k:ℝ)+1)*tan t^2+n + C t - R t*n*tan t
  let B := fun t => ((n:ℝ)-k)*tan t + R t
  have hg (t) (ht : t ∈ I) := G_derivative k hn hc ht (hd t ht)
  have hf (t) (ht : t ∈ I) := first_derivative k hn hc ht (hd t ht) (he t ht)
  have hT : ContinuousOn tan I :=
    fun t ht => (tan_derivative ht).continuousAt.continuousWithinAt
  have hR : ContinuousOn R I := by
    have hc' : ContinuousOn h I := hc.mono Ioo_subset_Icc_self
    have hg' : ContinuousOn (G n k h) I :=
      fun t ht => (hg t ht).continuousAt.continuousWithinAt
    have hf' : ContinuousOn (first n k h d) I :=
      fun t ht => (hf t ht).continuousAt.continuousWithinAt
    have hd' : ContinuousOn d I := fun t ht => (he t ht).continuousAt.continuousWithinAt
    exact (continuousOn_const.div (continuousOn_const.mul hc')
      (fun t ht => (mul_pos hk' (hp t ht)).ne')).mul
      (((continuousOn_const.mul hd').add ((continuousOn_const.mul hg').mul hT)).sub hf')
  have hA : ContinuousOn A I :=
    (((continuousOn_const.mul (hT.pow 2)).add continuousOn_const).add hC).sub
      ((hR.mul continuousOn_const).mul hT)
  have hB : ContinuousOn B I := (continuousOn_const.mul hT).add hR
  have hl (t) (ht : t ∈ I) :
      second n k h d e t ≤ A t * G n k h t + B t * first n k h d t := by
    have hi := square_identity n hk d e (hp t ht)
    have hj := htest t ht
    unfold test at hj
    dsimp only [A,B,R]
    linarith only [hi,hj]
  intro x hx
  by_contra! hle
  exact excludes_zero hn hk hc htop hx fun _ ht hxt =>
    strong_minimum hnn hg hf hA hB hl hx ht hxt (le_antisymm hle (hnn x hx))

/-- The case p = 1. -/
theorem firey (hn : 0 < n) (hk : 0 < k) (hc : ContinuousOn ψ band)
    (hp : ∀ t ∈ band, 0 < ψ t) (hd : ∀ t ∈ I, HasDerivAt ψ (d t) t)
    (he : ∀ t ∈ I, HasDerivAt d (e t) t) (hnn : ∀ t ∈ I, 0 ≤ G n k ψ t)
    (htest : ∀ t ∈ I, test k (ψ t) (d t) (e t) ≤ 0) :
    ∀ x ∈ I, 0 < G n k ψ x :=
  positive (C:=fun _ => 0) hn hk hc hp hd he hnn continuousOn_const
    (by simpa only [zero_mul] using htest)

end Latitude
end ParabolicCurvature
