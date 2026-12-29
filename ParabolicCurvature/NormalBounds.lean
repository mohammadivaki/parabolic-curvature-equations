import ParabolicCurvature.Gradient
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Lemma 5.1 (ii)

In either of the two noncompact dual spaces the last coordinate of the
normal equals the support. A strip between two horizontal sections of
the hyperquadric is compact in the positive definite background norm.
-/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

def normalStrip (E : Type) [NormedAddCommGroup E] (σ l L : ℝ) :=
  {u : E × ℝ | ‖u.1‖^2 - u.2^2 = σ ∧ u.2 ∈ Icc l L}

theorem normalStrip_compact [FiniteDimensional ℝ E] (σ l L : ℝ) (hl : 0 < l) :
    IsCompact (normalStrip E σ l L) := by
  have hc : IsClosed (normalStrip E σ l L) :=
    (isClosed_eq (by fun_prop : Continuous (fun u : E × ℝ => ‖u.1‖^2-u.2^2))
      continuous_const).inter (isClosed_Icc.preimage continuous_snd)
  apply (isCompact_closedBall (0 : E × ℝ) (|σ| + |L| + 1)).of_isClosed_subset hc
  rintro x ⟨hx,hx₁,hx₂⟩
  have ht := hl.trans_le hx₁
  rw [Metric.mem_closedBall,dist_zero_right, Prod.norm_def,Real.norm_eq_abs,abs_of_pos ht]
  apply max_le
  · have hm := pow_le_pow_left₀ ht.le hx₂ 2
    have hs := le_abs_self σ
    have hn := abs_nonneg σ
    rw [abs_of_pos (ht.trans_le hx₂)]
    by_contra! h
    have hb := ht.trans_le hx₂
    nlinarith [pow_lt_pow_left₀ h (by linarith : 0 ≤ |σ| + L + 1) (show (2:ℕ) ≠ 0 by decide),
      mul_nonneg hn hb.le, sq_nonneg |σ|]
  · linarith [abs_nonneg σ,le_abs_self L]

/-- Relation between support and height in the Minkowski model. -/
theorem normal_height (σ h s z u : ℝ) (hσ : σ * σ = 1)
    (hperp : u = 0) (hs : s = σ * (σ * z + h * u)) : z = s := by
  rw [hs,hperp,mul_zero,add_zero,← mul_assoc,hσ,one_mul]

/-- Uniform estimates for the ambient derivatives of every order of a
smooth extension. The constant depends only on the indicated compact sets
and the function. -/
theorem lemma_5_1_ii {Ω : Set V} {N : Set W} {l L : ℝ}
    (hΩ : IsCompact Ω) (hN : IsCompact N) {f : ℝ × V × W → ℝ}
    (hf : ∀ p ∈ Icc l L ×ˢ (Ω ×ˢ N), ContDiffAt ℝ ∞ f p) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc l L, ∀ x ∈ Ω, ∀ u ∈ N,
      ‖iteratedFDeriv ℝ m f (s,x,u)‖ ≤ C := by
  have hc := (isCompact_Icc (a:=l) (b:=L)).prod (hΩ.prod hN)
  have hd : ContinuousOn (fun p => ‖iteratedFDeriv ℝ m f p‖) (Icc l L ×ˢ (Ω ×ˢ N)) :=
    fun p hp => ((hf p hp).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨B,hB⟩ := hc.bddAbove_image hd
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun s hs x hx u hu => ?_⟩
  exact le_trans (hB ⟨(s,x,u),⟨hs,hx,hu⟩,rfl⟩) (le_max_right ..)

end ParabolicCurvature
