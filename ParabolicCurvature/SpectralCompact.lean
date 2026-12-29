import ParabolicCurvature.SpectralAverage

/-! # Smooth factorization of symmetric functions on compact sets -/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace ParabolicCurvature.Invariants

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


theorem compact_factor {n : ℕ} (H : (Fin n → ℝ) → ℝ) (hs : ContDiff ℝ ∞ H)
    (hc : HasCompactSupport H) (hp : ∀ x, ∀ σ : Equiv.Perm (Fin n), H (x ∘ σ) = H x)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g (elementaryInvariants x) = H x := by
  obtain ⟨f,ht⟩ := inversion H hs hc
  obtain ⟨g,hg,he⟩ := estimate hK hp ht
  have hn : (count n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  refine ⟨fun z ↦ (g (embed z)).re / (count n : ℝ),
    (Complex.reCLM.contDiff.comp (hg.comp (embed_smooth n))).div_const _,fun x hx ↦ ?_⟩
  dsimp only
  rw [← elem_embed,he x hx]
  simp [mul_div_cancel_left₀ _ hn]

end ParabolicCurvature.Invariants
