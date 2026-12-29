import ParabolicCurvature.EvolutionDirectData

/-! # The uniform estimates for Theorems 3.7 and 3.13 -/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

variable {n : ℕ} {a b C ε : ℝ} {P : PrescribedData n}

variable {M U : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {F : (Fin n → ℝ) → ℝ}

open ChristoffelMinkowski
variable {ψ : Ambient n → ℝ} {q c : ℝ}

namespace Slab

def DirectEstimate (F : (Fin n → ℝ) → ℝ) (ψ : Ambient n → ℝ) (q a b : ℝ) : Prop :=
  ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
    ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (T : Slab W D (Ambient n) F),
      T.Direct ψ q a b → (∀ x ∈ T.initial, ∀ i, T.κ x i = a⁻¹) →
      ∀ x i, ℓ ≤ T.κ x i ∧ T.κ x i ≤ L

theorem round_estimate_3_7 (h₁ : Assumption31i F) (h₂ : Assumption31ii F)
    (ha : 0 < a) (hab : a < b) (hq : 2 < q) (hψ : PositiveSmooth ψ) :
    DirectEstimate F ψ q a b := by
  obtain ⟨ℓ,C,hℓ,hC,h⟩ := direct_uniform (F:=F) ha b q hψ
  let A := max b (n*a)
  have hA : 0 < A := lt_max_of_lt_left (ha.trans hab)
  obtain ⟨B,hB,hest⟩ := estimate_3_7 (φ:=angular ψ) h₁ h₂ hA hℓ hC hq
  have hp : 0 < flatLimit n A ℓ C q := lt_max_of_lt_left hA
  refine ⟨_,B,inv_pos.mpr hp,hB,?_⟩
  intro W D _ _ _ _ T hd h₀
  exact hest T (h T hd) (fun x hx => le_max_of_le_right (round_initial h₀ x hx))

theorem round_estimate_3_13 (h₁ : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (ha : 0 < a) (hab : a < b) (hq : 2 < q) (hψ : PositiveSmooth ψ)
    (ht : Lambda F ∧ SphericalTest ψ q 1 ∨ SphericalTest ψ q ((q-1)/q)) :
    DirectEstimate F ψ q a b := by
  obtain ⟨ℓ,C,hℓ,hC,h⟩ := direct_uniform (F:=F) ha b q hψ
  let A := max (max b a⁻¹) (n*a)
  have hA : 0 < A := lt_max_of_lt_left (lt_max_of_lt_left (ha.trans hab))
  have hp : 0 < flatLimit n A ℓ C q := lt_max_of_lt_left hA
  have hu : a⁻¹ ≤ A := le_max_of_le_left (le_max_right _ _)
  rcases ht with ⟨hΛ,ht⟩|ht
  · obtain ⟨ε,he,hr⟩ := uniform_spherical_test hψ ht
    obtain ⟨B,hB,hest⟩ := estimate_3_13_i (φ:=angular ψ) h₁ hc hi hΛ hA hℓ hC hq he
    refine ⟨_,B,inv_pos.mpr hp,hB,?_⟩
    intro W D _ _ _ _ T hd h₀
    exact hest T (h T hd) (hd.ratio hψ hr)
      (fun x hx => le_max_of_le_right (round_initial h₀ x hx))
      (fun x hx i => (h₀ x hx i).trans_le hu)
  obtain ⟨ε,he,hr⟩ := uniform_spherical_test hψ ht
  refine ⟨_,max A (C / (q*ε*ℓ)),inv_pos.mpr hp,lt_max_of_lt_left hA,?_⟩
  intro W D _ _ _ _ T hd h₀
  exact T.estimate_3_13_ii h₁ hc hi hℓ hq he (h T hd) (hd.ratio hψ hr)
    (fun x hx => le_max_of_le_right (round_initial h₀ x hx))
    (fun x hx i => (h₀ x hx i).trans_le hu)

end Slab

end ParabolicCurvature.Evolution
