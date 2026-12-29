import ParabolicCurvature.CompactJets

/-! # The uniform positive radius condition in arbitrary tangent directions -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis

variable {n : ℕ} {a b d : ℝ} {z : Point n} {r : Fin n → ℝ}

theorem radii_lower (h : Radii z r) (hd : ∀ i, d ≤ r i) (v : Ambient n) :
    d * ‖Short.projection z.1.1 v‖^2 ≤
      ⟪Short.projection z.1.1 v,z.1.2.2 (Short.projection z.1.1 v)⟫ := by
  obtain ⟨_,e,he,hf⟩ := h
  have ha (i j) : ⟪e i,z.1.2.2 (e j)⟫ = if i = j then r i else 0 :=
    congrFun (congrFun hf i) j
  have h₀ (i : Fin n) : ⟪e i,Short.projection z.1.1 v⟫ = ⟪e i,v⟫ :=
    he.project_inner v i
  have h₁ (i : Fin n) : ⟪e i,z.1.2.2 (Short.projection z.1.1 v)⟫ = ⟪e i,v⟫ * r i := by
    rw [Short.projection_apply,← he.expansion v,map_sum,inner_sum]
    simp [map_smul,real_inner_smul_right,ha,mul_ite]
  have hx : Short.projection z.1.1 v = ∑ i, ⟪e i,v⟫ • e i := (he.expansion v).symm
  have expand (u : Ambient n) : ⟪Short.projection z.1.1 v,u⟫ =
      ∑ i, ⟪e i,v⟫ * ⟪e i,u⟫ := by
    rw [hx,sum_inner]
    simp only [real_inner_smul_left]
  rw [← real_inner_self_eq_norm_sq,expand,expand,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [h₁,h₀]
  nlinarith only [mul_le_mul_of_nonneg_right (hd i) (mul_self_nonneg ⟪e i,v⟫)]

end Analysis
end ParabolicCurvature
