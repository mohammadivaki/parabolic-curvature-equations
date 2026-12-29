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

/-- In the strictly convex case the weighted gradient estimates give
the sharp interval for the support. Here w = ϑ(r) and v = w/s. -/
theorem lemma_5_1_i_weighted {w s : ℝ} (hl : 0 < l) (hw : w ∈ Icc l L)
    (hs : 0 < s) (hv : w/s ≤ w/l) (hi : (w/s)⁻¹ ≤ L/w) :
    w/s + (w/s)⁻¹ ≤ 2*(L/l) ∧ s ∈ Icc l L := by
  have hp := hl.trans_le hw.1
  have hvp := div_pos hp hs
  have he : w / (w/s) = s := by field_simp
  have hL := hp.trans_le hw.2
  refine ⟨?_,?_,?_⟩
  · rw [two_mul]
    exact add_le_add (hv.trans (div_le_div_of_nonneg_right hw.2 hl.le))
      (hi.trans (div_le_div_of_nonneg_left hL.le hl hw.1))
  · have hh := (le_div_iff₀ hl).mp hv
    exact (le_div_iff₀ hvp).mpr (by rwa [mul_comm]) |>.trans_eq he
  · rw [inv_div] at hi
    exact (div_le_div_iff_of_pos_right hp).mp hi

/-- On a compact part of a strictly convex flow, the two weights are
v/ϑ and ϑ/v. Their extrema occur on the initial slice or at a point
with vanishing radial gradient. -/
theorem lemma_5_1_i_strict {s w : M → ℝ} (hl : 0 < l) (hw : ∀ x, w x ∈ Icc l L)
    (hs : ∀ x, 0 < s x) (hc : Continuous s)
    (hmin : ∀ x, (∀ y, s x ≤ s y) → l ≤ s x)
    (hmax : ∀ x, (∀ y, s y ≤ s x) → s x ≤ L) (y : M) :
    w y / s y + (w y / s y)⁻¹ ≤ 2*(L/l) ∧ s y ∈ Icc l L := by
  have hp := hl.trans_le (hw y).1
  refine lemma_5_1_i_weighted hl (hw y) (hs y) ?_ ?_
  · obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMinOn ⟨y,trivial⟩ hc.continuousOn
    have H (z) : s x ≤ s z := hm (show z ∈ univ from trivial)
    exact div_le_div_of_nonneg_left hp.le hl ((hmin x H).trans (H y))
  · obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ hc.continuousOn
    have H (z) : s z ≤ s x := hm (show z ∈ univ from trivial)
    rw [inv_div]
    exact div_le_div_of_nonneg_right ((H y).trans (hmax x H)) hp.le

end ParabolicCurvature
