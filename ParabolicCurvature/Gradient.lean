import ParabolicCurvature.Gerhardt

/-! # Lemma 5.1 (i) by the two gradient estimates in [27] -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open Real

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {n : ℕ}
    {σ a b R l L : ℝ}

def gradientConstant (a b R : ℝ) :=
  2 + exp ((R+1)*(b-a)) + exp (4*R*(b-a))

theorem lemma_5_1_i (S : WarpedGraph M n σ) (hσ : σ = 1 ∨ σ = -1)
    (hr : ∀ x, S.r x ∈ Icc a b) (hR : 0 < R) (hH : ∀ x, S.H x ≤ R)
    (_hl : 0 < l) (hw : ∀ x, S.w x ∈ Icc l L) (x : M) :
    let v := (S.y x)⁻¹
    let C := gradientConstant a b R
    v + v⁻¹ ≤ C ∧ S.s x ∈ Icc (l / C) (C * L) := by
  let C := gradientConstant a b R
  have hc : 0 < C := by unfold C gradientConstant; positivity
  have hy := S.positive x
  have hm : (S.y x)⁻¹ + S.y x ≤ C := by
    unfold C gradientConstant
    rcases hσ with h|h <;> subst σ
    · obtain ⟨h₁,h₂⟩ := S.riemannian hr hR hH x
      rw [one_le_inv₀ hy] at h₁
      linarith [exp_pos (4*R*(b-a))]
    · obtain ⟨h₁,h₂⟩ := S.lorentzian hr hR hH x
      linarith [(inv_le_one_of_one_le₀ h₁),exp_pos ((R+1)*(b-a))]
  have he : S.y x * S.w x = S.s x := div_mul_cancel₀ _ (S.pw x).ne'
  have he' : (S.y x)⁻¹ * S.s x = S.w x := by rw [← he,inv_mul_cancel_left₀ hy.ne']
  refine ⟨by simpa only [inv_inv] using hm, ?_, ?_⟩
  · rw [div_le_iff₀ hc,mul_comm]
    exact (hw x).1.trans (he' ▸ mul_le_mul_of_nonneg_right
      (show (S.y x)⁻¹ ≤ C by linarith) (S.ps x).le)
  · exact he.symm.trans_le (mul_le_mul (by linarith [inv_pos.mpr hy]) (hw x).2 (S.pw x).le hc.le)

end ParabolicCurvature
