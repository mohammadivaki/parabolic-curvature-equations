import ParabolicCurvature.SpectralCutoff

/-! # Smooth extension by approximation on shrinking complex neighborhoods -/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace ParabolicCurvature.Invariants

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {f : E → ℂ} {s : Set E} {r b : ℝ}

def cost (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * bound E j * factor (k-j)

theorem factor_nonneg (k : ℕ) : 0 ≤ factor k := by
  induction k with
  | zero => simp [factor]
  | succ k ih => rw [factor]; positivity

theorem bound_nonneg (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (k : ℕ) : 0 ≤ bound E k :=
  MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _

theorem cost_nonneg (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (k : ℕ) : 0 ≤ cost E k :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (by positivity)
    (bound_nonneg E j)) (factor_nonneg _)

theorem cutoff_derivatives (hr : 0 < r) (hf : ContDiff ℂ ∞ f) (hb : 0 ≤ b)
    (h : ∀ z ∈ s, ∀ y ∈ ball z (4*r), ‖f y‖ ≤ b) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y ↦ cutoff s r y • f y) x‖ ≤
      cost E k * ((r⁻¹)^k * b) := by
  rcases cutoff_support hr x s with h₀ | ⟨z,hz,hxz⟩
  · have he : (fun y ↦ cutoff s r y • f y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [h₀] with y hy
      rw [hy,zero_smul]
    have hn := cost_nonneg E k
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero,norm_zero]; positivity
    | succ k => rw [iteratedFDeriv_const_of_ne (by simp),Pi.zero_apply,norm_zero]; positivity
  have hc : ∀ y ∈ ball x r, ‖f y‖ ≤ b := by
    intro y hy
    exact h z hz y (mem_ball.mpr (by linarith [dist_triangle y x z,mem_ball.mp hy]))
  refine (norm_iteratedFDeriv_smul_le (cutoff_smooth s r) (hf.restrict_scalars ℝ)
    x (n:=k) (by simp)).trans ?_
  rw [cost,Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : (r⁻¹)^k = (r⁻¹)^j * (r⁻¹)^(k-j) := by rw [← pow_add,Nat.add_sub_of_le hjk]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (cutoff_bound s hr j x)
    (show 0 ≤ (k.choose j:ℝ) by positivity)) (cauchy (k-j) hf hr hc)
      (norm_nonneg _) (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (bound_nonneg E j)))).trans_eq ?_
  rw [he]
  ring

def radius (d i : ℕ) : ℝ := ((i:ℝ)+1)⁻¹ ^ d

theorem radius_pos (d i : ℕ) : 0 < radius d i := by unfold radius; positivity

theorem extend {d : ℕ} {p : ℕ → E → ℂ} {b : ℕ → ℝ}
    (hp : ∀ i, ContDiff ℂ ∞ (p i))
    (hb : ∀ i, 0 ≤ b i)
    (hs : ∀ k : ℕ, Summable (fun i : ℕ ↦ ((i:ℝ)+1)^k * b i))
    (he : ∀ i, ∀ z ∈ s, ∀ y ∈ ball z (4*radius d i), ‖p (i+1) y - p i y‖ ≤ b i) :
    ∃ g : E → ℂ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ s, ∀ z, Tendsto (fun i ↦ p i x) atTop (𝓝 z) → g x = z := by
  let a (i : ℕ) (x : E) := cutoff s (radius d i) x • (p (i+1) x - p i x)
  have ha : ContDiff ℝ ∞ (fun x ↦ ∑' i, a i x) := by
    refine contDiff_tsum (v:=fun (k i : ℕ) ↦ cost E k * (((i:ℝ)+1)^(d*k) * b i)) (fun i ↦ ?_)
      (fun k _ ↦ (hs _).mul_left _) ?_
    · exact (cutoff_smooth _ _).smul (((hp (i+1)).sub (hp i)).restrict_scalars ℝ)
    intro k i x _
    simpa only [a,radius,← inv_pow,inv_inv,pow_mul] using
      cutoff_derivatives (radius_pos d i) ((hp (i+1)).sub (hp i)) (hb i) (he i) k x
  refine ⟨fun x ↦ p 0 x + ∑' i, a i x,((hp 0).restrict_scalars ℝ).add ha,fun x hx z ht ↦ ?_⟩
  have hsum : Summable (fun i ↦ a i x) := by
    have hu : Summable b := by simpa using hs 0
    apply Summable.of_norm_bounded hu
    intro i
    dsimp only [a]
    rw [cutoff_one hx,one_smul]
    exact he i x hx x (mem_ball_self (mul_pos (by norm_num) (radius_pos d i)))
  have ht' : Tendsto (fun m ↦ ∑ i ∈ Finset.range m, a i x) atTop (𝓝 (z - p 0 x)) := by
    simpa only [a,cutoff_one hx,one_smul,Finset.sum_range_sub] using
      (show Tendsto (fun m ↦ ∑ i ∈ Finset.range m, (p (i+1) x - p i x))
          atTop (𝓝 (z - p 0 x)) from by
        simp_rw [Finset.sum_range_sub (fun i ↦ p i x)]
        exact ht.sub_const _)
  dsimp only
  rw [tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ht']
  abel

end ParabolicCurvature.Invariants
