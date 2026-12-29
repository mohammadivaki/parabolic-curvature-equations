import ParabolicCurvature.EvolutionLower
import ParabolicCurvature.CurvatureConcave
import ParabolicCurvature.CurvatureBounds

/-! # Upper bounds on the principal curvatures under Assumption 3.9 -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

open Curvature

variable {F : (Fin n → ℝ) → ℝ} {a C H δ q ε l L : ℝ} {φ : V → ℝ} {i : Fin n}

theorem second_nonpos (hf : c.Frame) (hg : IsSpectral f.F F)
    (h : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) F)
    (hκ : c.κ ∈ gammaPlus n) (i : Fin n) : secondF f i ≤ 0 := by
  apply f.second_nonpos hf hg h hc hκ
  intro j k
  rw [field_D _ hf.Areg,field_D _ hf.Areg,hf.symmetric_first]

/-- On Γₗ one has F ≥ nl. This also covers negative real exponents
in Definition 3.12. -/
theorem lambda_bound (h : Assumption31i F) (hΛ : Lambda F) (hl : 0 < l) (hL : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ κ ∈ gammaEps (n:=n) l, F κ ≤ L → ∀ j,
      partialCurvature F κ j * κ j ^ 2 ≤ B := by
  obtain ⟨γ,hγ⟩ := hΛ
  obtain ⟨C,hC,hb⟩ := hγ l hl
  have hn := h.dimension_pos
  refine ⟨C * max (L^γ) ((l * n)^γ), by positivity, ?_⟩
  intro κ hκ hF j
  have hm := h.strictMonoOn.monotoneOn (show (fun _ => l) ∈ gammaPlus n from fun _ => hl)
    hκ.1 hκ.2
  rw [value_const h hl] at hm
  refine (hb κ hκ j).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rcases le_total 0 γ with hp | hp
  · exact le_max_of_le_left (Real.rpow_le_rpow (h.positive _ hκ.1).le hF hp)
  exact le_max_of_le_right (Real.rpow_le_rpow_of_nonpos (mul_pos hl hn) hm hp)

theorem top_flat_spectral (h : c.Motion (velocity d f)) (hp : Power d q φ)
    (hq : 2 < q) (hΦ : f.Φ = id) (hK : c.K = 0) (hσ : c.σ = 1)
    (hs : IsSpectral f.F F) (h₁ : Assumption31i F) (h₂ : ConcaveOn ℝ (gammaPlus n) F)
    (hk : c.κ ∈ gammaPlus n) (hmax : ∀ j, c.κ j ≤ c.κ i)
    (hF : f.value c.z ≤ d.value c.z)
    (hl : -C ≤ d.linearPart i) (ha : 0 < a) (hd : a ≤ d.value c.z)
    (he : 0 < ε) (hr : ε ≤ (q-1)/q + Power.ratio c q φ i)
    (hm : PastMax c (fun y => c.h i i y / c.g i i y)) :
    c.κ i ≤ C / (q*ε*a) :=
  top_flat h hp hq hΦ hK hσ (fun j => (f.weight_pos h.toFrame hs h₁ hk j).le)
    (second_nonpos h.toFrame hs h₁ h₂ hk i) hk hmax hF
    hl ha hd he hr hm

theorem top_deSitter_spectral (h : c.Motion (velocity d f)) (hp : Power d q φ)
    (hq : q < 0) (hΦ : f.Φ = id) (hK : c.K = 1) (hσ : c.σ = -1)
    (hs : IsSpectral f.F F) (h₁ : Assumption31i F) (h₂ : ConcaveOn ℝ (gammaPlus n) F)
    (hk : c.κ ∈ gammaPlus n) (hmax : ∀ j, c.κ j ≤ c.κ i)
    (hl : -C ≤ d.linearPart i) (ha : 0 < a) (hd : a ≤ d.value c.z)
    (he : 0 < ε) (hr : Power.ratio c q φ i ≤ 1 - ε)
    (hm : PastMax c (fun y => c.h i i y / c.g i i y)) :
    c.κ i ≤ (C+2*n) / (-q*ε*a) :=
  top_deSitter h hp hq hΦ hK hσ (fun j => (f.weight_pos h.toFrame hs h₁ hk j).le)
    (second_nonpos h.toFrame hs h₁ h₂ hk i) (hk i) (value_le_max h.toFrame hs h₁ hk hmax)
    hl ha hd he hr hm

end ParabolicCurvature.Evolution
