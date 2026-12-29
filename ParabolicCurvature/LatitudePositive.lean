import ParabolicCurvature.LatitudeIntegral

/-! # The maximum principle argument in Remark 3.10 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

namespace Latitude
open Real MeasureTheory

variable {n k : ℕ} {h d e s ψ : ℝ → ℝ} {x : ℝ}


/-- Vanishing of G up to the north pole would make h cosᵏ constant there. -/
theorem excludes_zero (hn : 0 < n) (hk : 0 < k)
    (hc : ContinuousOn h band) (hp : ∀ t ∈ I, 0 < h t)
    (hd : ∀ t ∈ I, HasDerivAt h (d t) t) (hnn : ∀ t ∈ I, 0 ≤ G n k h t)
    (hx : x ∈ I) (hz : ∀ t ∈ I, x ≤ t → G n k h t = 0) : False := by
  let f := fun t => h t * cos t ^ k
  have hf : ContinuousOn f (Icc x (π/2)) :=
    (hc.mul (continuous_cos.pow k).continuousOn).mono (Icc_subset_Icc hx.1.le le_rfl)
  have he (t : ℝ) (ht : t ∈ Ioo x (π/2)) : HasDerivAt f 0 t := by
    have hu : t ∈ I := ⟨hx.1.trans ht.1,ht.2⟩
    have h₀ := hz t hu ht.1.le
    have hm : IsLocalMin (G n k h) t :=
      Filter.eventually_of_mem (opened.mem_nhds hu) fun y hy => h₀.le.trans (hnn y hy)
    have h₁ := hm.hasDerivAt_eq_zero (G_derivative k hn hc hu (hd t hu))
    simp only [first,h₀,mul_zero,zero_mul,add_zero,sub_eq_zero] at h₁
    apply ((hd t hu).fun_mul ((hasDerivAt_cos t).fun_pow k)).congr_deriv
    rw [h₁,tan_eq_sin_div_cos,← Nat.sub_add_cancel hk,pow_succ,Nat.add_sub_cancel]
    have hh := (cos_pos hu).ne'
    field_simp
    ring
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hx.2 hf he
  have h₁ : f (π/2) = 0 := by simp [f,zero_pow hk.ne']
  have h₂ : 0 < f x := mul_pos (hp x hx) (pow_pos (cos_pos hx) _)
  rw [h₁] at ht
  exact (div_neg_of_neg_of_pos (sub_neg.mpr h₂) (sub_pos.mpr hx.2)).ne ht.symm

def test (k : ℝ) (h d e : ℝ) :=
  e - (k+1)/(k*h)*d^2 - k*h

theorem positive {C : ℝ → ℝ} (hn : 0 < n) (hk : 0 < k)
    (hc : ContinuousOn h band) (hp : ∀ t ∈ I, 0 < h t)
    (hd : ∀ t ∈ I, HasDerivAt h (d t) t) (he : ∀ t ∈ I, HasDerivAt d (e t) t)
    (hnn : ∀ t ∈ I, 0 ≤ G n k h t)
    (hC : ContinuousOn C I)
    (htest : ∀ t ∈ I, test k (h t) (d t) (e t) ≤ C t * G n k h t) :
    ∀ x ∈ I, 0 < G n k h x := by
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
  exact excludes_zero hn hk hc hp hd hnn hx fun _ ht hxt =>
    strong_minimum hnn hg hf hA hB hl hx ht hxt (le_antisymm hle (hnn x hx))

/-- The case p = 1. -/
theorem firey (hn : 0 < n) (hk : 0 < k) (hc : ContinuousOn ψ band)
    (hp : ∀ t ∈ I, 0 < ψ t) (hd : ∀ t ∈ I, HasDerivAt ψ (d t) t)
    (he : ∀ t ∈ I, HasDerivAt d (e t) t) (hnn : ∀ t ∈ I, 0 ≤ G n k ψ t)
    (htest : ∀ t ∈ I, test k (ψ t) (d t) (e t) ≤ 0) :
    ∀ x ∈ I, 0 < G n k ψ x :=
  positive (C:=fun _ => 0) hn hk hc hp hd he hnn continuousOn_const
    (by simpa only [zero_mul] using htest)

end Latitude
end ParabolicCurvature
