import ParabolicCurvature.SpectralFourierDefs

/-! # Rapid decay of the Fourier integral over successive annuli -/

noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped SchwartzMap

namespace ParabolicCurvature.Invariants

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {n : ℕ}

private def shell (n i : ℕ) : Set (V n) :=
  closedBall (0 : V n) ↑(i+1 : ℕ) \ closedBall 0 (i:ℝ)

private theorem measurable_shell (n i : ℕ) : MeasurableSet (shell n i) :=
  isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet

private theorem mem_shell {i : ℕ} {v : V n} :
    v ∈ shell n i ↔ (i:ℝ) < ‖v‖ ∧ ‖v‖ ≤ (i:ℝ)+1 := by
  simp [shell, Metric.mem_closedBall, and_comm]

private theorem disjoint_shell (n : ℕ) : Pairwise (Function.onFun Disjoint (shell n)) := by
  have h : ∀ i j : ℕ, i < j → Disjoint (shell n i) (shell n j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro v hi hj
    have hij' : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hij
    exact (not_lt.mpr ((mem_shell.mp hi).2.trans hij')) (mem_shell.mp hj).1
  intro i j hij
  rcases hij.lt_or_gt with h' | h'
  · exact h i j h'
  · exact (h j i h').symm

private theorem wave_shell {i : ℕ} {R : ℝ} {x : Fin n → ℂ}
    (hx : ∀ j, |(x j).im| * ((i:ℝ)+1) ≤ R) {v : V n} (hv : v ∈ shell n i) :
    ‖wave v x‖ ≤ Real.exp (2 * Real.pi * (n * R)) := by
  have h : |∑ j, v j * (x j).im| ≤ (n:ℝ) * R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj : ∀ j, |v j * (x j).im| ≤ R := by
      intro j
      have hvj : |v j| ≤ (i:ℝ)+1 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v j).trans (mem_shell.mp hv).2
      rw [abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left hvj (abs_nonneg _)).trans (hx j)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)
  rw [wave, Complex.norm_exp, Real.exp_le_exp, Complex.mul_I_re]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.im_sum]
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h) (by positivity)

private theorem shell_weight {i k : ℕ} {v : V n} (hv : v ∈ shell n i) :
    ((i:ℝ)+1)^k ≤ 2^k * (‖v‖^k + 1) := by
  have hi := (mem_shell.mp hv).1
  rcases le_total ‖v‖ 1 with h | h
  · have h' : (i:ℝ)+1 ≤ 2 := by linarith
    refine (pow_le_pow_left₀ (by positivity) h' k).trans ?_
    exact le_mul_of_one_le_right (by positivity) (by simp)
  have h' : (i:ℝ)+1 ≤ 2 * ‖v‖ := by linarith
  refine (pow_le_pow_left₀ (by positivity) h' k).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

private theorem summable_shell (f : 𝓢(V n, ℂ)) {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    Summable (fun i : ℕ ↦ ((i:ℝ)+1)^k * (∫ v in shell n i, C * ‖f v‖)) := by
  let g : V n → ℝ := fun v => (2^k * C) * (‖v‖^k * ‖f v‖ + ‖f v‖)
  have hg : Integrable g := ((f.integrable_pow_mul volume k).add f.integrable.norm).const_mul _
  have hs := (hasSum_integral_iUnion (measurable_shell n) (disjoint_shell n)
    hg.integrableOn).summable
  refine Summable.of_nonneg_of_le ?_ ?_ hs
  · intro i
    exact mul_nonneg (by positivity) (integral_nonneg (fun _ => mul_nonneg hC (norm_nonneg _)))
  intro i
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((f.integrable.norm.const_mul C).const_mul _).integrableOn
    hg.integrableOn (measurable_shell n i) ?_
  intro v hv
  calc
    _ ≤ (2^k * (‖v‖^k + 1)) * (C * ‖f v‖) :=
      mul_le_mul_of_nonneg_right (shell_weight hv) (by positivity)
    _ = g v := by dsimp [g]; ring

/-- On complex strips shrinking inversely with the truncation radius, successive
differences have bounds summable against every polynomial weight. -/
theorem tail (f : 𝓢(V n, ℂ)) {R : ℝ} (_hR : 0 < R) :
    ∃ b : ℕ → ℝ, (∀ i, 0 ≤ b i) ∧
      (∀ k : ℕ, Summable (fun i : ℕ ↦ ((i:ℝ)+1)^k * b i)) ∧
      ∀ (i : ℕ) (x : Fin n → ℂ), (∀ j, |(x j).im| * ((i:ℝ)+1) ≤ R) →
        ‖trunc f (i+1) x - trunc f i x‖ ≤ b i := by
  let C := Real.exp (2 * Real.pi * (n * R))
  have hC : 0 ≤ C := (Real.exp_pos _).le
  refine ⟨fun i => ∫ v in shell n i, C * ‖f v‖,
    fun _ => integral_nonneg (fun _ => mul_nonneg hC (norm_nonneg _)),
    summable_shell f hC, ?_⟩
  intro i x hx
  have hc : Continuous (fun v => wave v x * f v) := by
    unfold wave
    fun_prop
  have hi : IntegrableOn (fun v => wave v x * f v)
      (closedBall 0 ↑(i+1 : ℕ)) volume :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hc.continuousOn
  have hsub : closedBall (0 : V n) (i : ℝ) ⊆ closedBall 0 ↑(i+1 : ℕ) :=
    closedBall_subset_closedBall (by simp)
  unfold trunc
  rw [← setIntegral_sdiff isClosed_closedBall.measurableSet hi hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on (hi.mono_set sdiff_subset).norm
    (f.integrable.norm.const_mul C).integrableOn (measurable_shell n i) ?_
  intro v hv
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (wave_shell hx hv) (norm_nonneg _)

end ParabolicCurvature.Invariants
