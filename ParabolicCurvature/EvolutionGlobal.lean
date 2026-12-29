import ParabolicCurvature.EvolutionSlab

/-! # The uniform estimates of Section 5.1 -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

open Curvature

variable {n : ℕ} {M U V : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (Fin n → ℝ) → ℝ}

namespace Slab

variable [CompactSpace M] (S : Slab M U V F) {A C a H L R ε q δ τ : ℝ} {φ : V → ℝ}

/-- The bounds for ϕ and its first two derivatives from Lemma 5.1,
and a quantitative form of (3.1). -/
structure InverseData (S : Slab M U V F) (a C : ℝ) : Prop where
  outer : ∀ x, (S.speed x).Φ = fun y => -y⁻¹
  value : ∀ x, |S.g x| ≤ C
  linear : ∀ x i, (S.datum x).linearPart i ≤ C
  constPart : ∀ x i, (S.datum x).constantPart i ≤ C
  strict : ∀ x i, (S.chart x).K * S.g x + (S.datum x).xx i ≤ -a

structure RadialData (S : Slab M U V F) (C δ H : ℝ) : Prop where
  lower : ∀ x, 2 * δ ≤ S.theta x
  upper : ∀ x, S.theta x ≤ H
  normal : ∀ x, |(S.chart x).B ((S.chart x).N (S.chart x).z) (S.radial x).pole| ≤ C
  drift : ∀ x, |driftTheta (S.datum x)| ≤ C

def traceLimit (n : ℕ) (A a C : ℝ) := max A (max 1 (((n:ℝ)*(2*C+2)+C)*n/a))

def weightedLimit (n : ℕ) (A a C τ δ H : ℝ) :=
  max A (weightedConstant n a C (C^2 / (δ*τ) + C^2 + C) δ) / δ * H

theorem traceLimit_pos (n : ℕ) (A a C : ℝ) : 0 < traceLimit n A a C :=
  lt_max_of_lt_right (lt_max_of_lt_left one_pos)

theorem weightedLimit_pos (n : ℕ) (A a C τ : ℝ) (hd : 0 < δ) (hH : 0 < H) :
    0 < weightedLimit n A a C τ δ H :=
  mul_pos (div_pos (lt_max_of_lt_right (lt_max_of_lt_left one_pos)) hd) hH

/-- Lemma 5.2 on every compact subinterval of strict convexity, K ≤ 0. -/
theorem lemma_5_2_nonpos (h₁ : Assumption31i F) (h₂ : Assumption31ii F)
    (hK : ∀ x, (S.chart x).K ≤ 0) (hσ : ∀ x, (S.chart x).σ = 1)
    (ha : 0 < a) (hC : 0 ≤ C) (h : S.InverseData a C)
    (h₀ : ∀ x ∈ S.initial, S.B x ≤ A) :
    ∀ x i, (traceLimit n A a C)⁻¹ ≤ S.κ x i := by
  apply S.lower_of_trace
  apply S.trace_bound h₀
  intro x hx hm
  exact lemma_5_2_nonpos_spectral (S.motion x hx) (S.inverse x) (S.convex x) ha hC
    (hK x) (hσ x) (h.outer x) (S.spectral x) h₁ h₂ (h.strict x) (h.linear x)
    (h.constPart x) (abs_le.mp (h.value x)).2 hm

/-- The bound is chosen before the motion and is independent of its length. -/
theorem euclidean (h₁ : Assumption31i F) (h₂ : Assumption31ii F)
    (A : ℝ) (ha : 0 < a) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : Slab M U V F,
      (∀ x, (T.chart x).K ≤ 0) → (∀ x, (T.chart x).σ = 1) →
      T.InverseData a C → (∀ x ∈ T.initial, T.B x ≤ A) →
      (∀ x, F (T.κ x) ≤ C) →
      ∀ x i, (traceLimit n A a C)⁻¹ ≤ T.κ x i ∧ T.κ x i ≤ B := by
  obtain ⟨B,hB,hb⟩ := h₂.upper_curvature h₁ (inv_pos.mpr (traceLimit_pos n A a C)) hC
  refine ⟨B,hB,?_⟩
  intro T hK hσ h h₀ hF x i
  have hl := T.lemma_5_2_nonpos h₁ h₂ hK hσ ha hC.le h h₀ x
  exact ⟨hl i,hb _ hl (hF x) i⟩

theorem lemma_5_2_sphere (h₁ : Assumption31i F) (h₃ : Assumption31iii F)
    (hK : ∀ x, (S.chart x).K = 1) (hσ : ∀ x, (S.chart x).σ = 1)
    (ha : 0 < a) (hC : 1 ≤ C) (hA : 0 ≤ A) (hδ : 0 < δ)
    (h : S.InverseData a C) (hr : S.RadialData C δ H)
    (h₀ : ∀ x ∈ S.initial, S.B x ≤ A) :
    ∀ x i, (weightedLimit n A a C n δ H)⁻¹ ≤ S.κ x i := by
  apply S.lower_of_trace
  apply S.weighted_trace_bound (by exact_mod_cast h₁.dimension_pos) hδ hr.lower hr.upper hA h₀
  intro x hx hm
  have hh := h.strict x
  rw [hK x,one_mul] at hh
  exact Evolution.lemma_5_2_sphere (S.motion x hx) (S.inverse x) (S.convex x)
    ha hC (hK x) (hσ x) (h.outer x) (S.spectral x) h₁ h₃ hh (h.linear x)
    (h.constPart x) (h.value x) (hr.normal x) (hr.drift x) hδ (hr.lower x) hm

theorem lemma_5_2_deSitter (h₁ : Assumption31i F) (h₄ : Assumption31iv F)
    (hK : ∀ x, (S.chart x).K = 1) (hσ : ∀ x, (S.chart x).σ = -1)
    (ha : 0 < a) (hC : 1 ≤ C) (hA : 0 ≤ A) (hδ : 0 < δ)
    (h : S.InverseData a C) (hr : S.RadialData C δ H)
    (h₀ : ∀ x ∈ S.initial, S.B x ≤ A) :
    ∀ x i, (weightedLimit n A a C (traceFloor h₁ h₄) δ H)⁻¹ ≤ S.κ x i := by
  apply S.lower_of_trace
  apply S.weighted_trace_bound (by exact_mod_cast h₁.dimension_pos) hδ hr.lower hr.upper hA h₀
  intro x hx hm
  have hh := h.strict x
  rw [hK x,one_mul] at hh
  exact Evolution.lemma_5_2_deSitter (S.motion x hx) (S.inverse x) (S.convex x)
    ha hC (hK x) (hσ x) (h.outer x) (S.spectral x) h₁ h₄ hh (h.linear x)
    (h.constPart x) (h.value x) (hr.normal x) (hr.drift x) hδ (hr.lower x) hm

end Slab
end ParabolicCurvature.Evolution
