import ParabolicCurvature.EvolutionBounds

/-! # The estimates for B in Lemma 5.2 and Section 5.3 -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

open Curvature

variable {F : (Fin n → ℝ) → ℝ} {a C H δ q : ℝ} {φ : V → ℝ}

/-- Lemma 5.2, Euclidean and hyperbolic ambient spaces. -/
theorem lemma_5_2_nonpos_spectral (h : c.Motion (velocity d f)) (hb : Inverse c b)
    (hκ : c.κ ∈ gammaPlus n) (ha : 0 < a) (hC : 0 ≤ C)
    (hK : c.K ≤ 0) (hσ : c.σ = 1) (hΦ : f.Φ = fun x => -x⁻¹)
    (hs : IsSpectral f.F F) (h₁ : Assumption31i F) (h₂ : Assumption31ii F)
    (hxx : ∀ i, c.K * d.value c.z + d.xx i ≤ -a)
    (hl : ∀ i, d.linearPart i ≤ C) (hc : ∀ i, d.constantPart i ≤ C)
    (hd : d.value c.z ≤ C) (hm : PastMax c (traceB b)) :
    traceB b c.z ≤ max 1 (((n:ℝ) * (2*C+2) + C) * n / a) := by
  have hn : 0 < n := by exact_mod_cast h₁.dimension_pos
  exact lemma_5_2_nonpos h hb hκ hn ha hC hK hσ hΦ
    ((f.spectral_value h.toFrame hs hκ).symm ▸ h₁.positive _ hκ)
    (fun i => (f.weight_pos h.toFrame hs h₁ hκ i).le)
    (inverse_quadratic h.toFrame hs h₁ h₂.inverse_concave hκ)
    (inverse_le_trace h.toFrame hs h₁ hb hκ) hxx hl hc hd hm

/-- The constant in (5.3) depends only on the curvature function. -/
def traceFloor (h₁ : Assumption31i F) (h₄ : Assumption31iv F) : ℝ :=
  (h₄.trace_pos h₁).choose

theorem traceFloor_pos (h₁ : Assumption31i F) (h₄ : Assumption31iv F) :
    0 < traceFloor h₁ h₄ :=
  (h₄.trace_pos h₁).choose_spec.1

theorem traceFloor_le (hf : c.Frame) (hs : IsSpectral f.F F) (hκ : c.κ ∈ gammaPlus n)
    (h₁ : Assumption31i F) (h₄ : Assumption31iv F) :
    traceFloor h₁ h₄ ≤ f.tr := by
  simp only [tr,f.spectral_weight hf hs h₁ hκ]
  exact (h₄.trace_pos h₁).choose_spec.2 _ hκ

/-- Lemma 5.2, spherical ambient space. -/
theorem lemma_5_2_sphere (h : c.Motion (velocity d f)) (hb : Inverse c b)
    (hκ : c.κ ∈ gammaPlus n) (ha : 0 < a) (hC : 1 ≤ C)
    (hK : c.K = 1) (hσ : c.σ = 1) (hΦ : f.Φ = fun x => -x⁻¹)
    (hs : IsSpectral f.F F) (h₁ : Assumption31i F) (h₃ : Assumption31iii F)
    (hxx : ∀ i, d.value c.z + d.xx i ≤ -a)
    (hl : ∀ i, d.linearPart i ≤ C) (hc : ∀ i, d.constantPart i ≤ C)
    (hφ : |d.value c.z| ≤ C)
    (hz : |c.B (c.N c.z) r.pole| ≤ C) (hg : |driftTheta d| ≤ C)
    (hδ : 0 < δ) (hd : 2*δ ≤ r.theta c.z)
    (hm : PastMax c (fun y => logTest δ (traceB b y) (r.theta y))) :
    traceB b c.z ≤ weightedConstant n a C (C^2 / (δ*n) + C^2 + C) δ := by
  have hn : 0 < n := by exact_mod_cast h₁.dimension_pos
  exact lemma_5_2_positive h hb hκ hn ha hC hK
    (.inl hσ) hΦ
    ((f.spectral_value h.toFrame hs hκ).symm ▸ h₁.positive _ hκ)
    (fun i => (f.weight_pos h.toFrame hs h₁ hκ i).le)
    (inverse_quadratic h.toFrame hs h₁ h₃.inverse_concave hκ)
    h₁.dimension_pos (f.trace_ge h.toFrame hs h₁ h₃.concave hκ)
    (inverse_le_trace h.toFrame hs h₁ hb hκ) hxx hl hc hφ hz hg hδ hd hm

/-- Lemma 5.2, de Sitter ambient space. -/
theorem lemma_5_2_deSitter (h : c.Motion (velocity d f)) (hb : Inverse c b)
    (hκ : c.κ ∈ gammaPlus n) (ha : 0 < a) (hC : 1 ≤ C)
    (hK : c.K = 1) (hσ : c.σ = -1) (hΦ : f.Φ = fun x => -x⁻¹)
    (hs : IsSpectral f.F F) (h₁ : Assumption31i F) (h₄ : Assumption31iv F)
    (hxx : ∀ i, d.value c.z + d.xx i ≤ -a)
    (hl : ∀ i, d.linearPart i ≤ C) (hc : ∀ i, d.constantPart i ≤ C)
    (hφ : |d.value c.z| ≤ C)
    (hz : |c.B (c.N c.z) r.pole| ≤ C) (hg : |driftTheta d| ≤ C)
    (hδ : 0 < δ) (hd : 2*δ ≤ r.theta c.z)
    (hm : PastMax c (fun y => logTest δ (traceB b y) (r.theta y))) :
    traceB b c.z ≤ weightedConstant n a C (C^2 / (δ*traceFloor h₁ h₄) + C^2 + C) δ := by
  have hn : 0 < n := by exact_mod_cast h₁.dimension_pos
  exact lemma_5_2_positive h hb hκ hn ha hC hK
    (.inr ⟨hσ,f.square_le h.toFrame hs h₁ h₄.convex hκ⟩) hΦ
    ((f.spectral_value h.toFrame hs hκ).symm ▸ h₁.positive _ hκ)
    (fun i => (f.weight_pos h.toFrame hs h₁ hκ i).le)
    (inverse_quadratic h.toFrame hs h₁ (h₄.inverse_properties h₁).inverse_concave hκ)
    (traceFloor_pos h₁ h₄) (traceFloor_le h.toFrame hs hκ h₁ h₄)
    (inverse_le_trace h.toFrame hs h₁ hb hκ) hxx hl hc hφ hz hg hδ hd hm

end ParabolicCurvature.Evolution
