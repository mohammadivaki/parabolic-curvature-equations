import ParabolicCurvature.EvolutionSphericalTest

/-! # The uniform support and derivative estimates for the prescribed power -/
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
def powerDatum (ψ : Ambient n → ℝ) (q : ℝ) (p : Args (Ambient n)) :=
  p.1 ^ (1-q) * angular ψ p.2.2

theorem powerDatum_reg (h : PositiveSmooth ψ) (q : ℝ) (ha : 0 < a)
    {p : Args (Ambient n)} (hp : p ∈ rangeSet n a b) :
    0 < powerDatum ψ q p ∧ ContDiffAt ℝ ∞ (powerDatum ψ q) p := by
  let u : Directions n := ⟨p.2.2,hp.2.2⟩
  have hh := ha.trans_le hp.1.1
  have hv : 0 < angular ψ u.val := by rw [angular_val]; exact h.positive u
  exact ⟨mul_pos (Real.rpow_pos_of_pos hh _) hv,
    (contDiffAt_fst.rpow_const_of_ne hh.ne').mul
      ((angular_smooth h u).comp (f:=fun y => y.2.2) p (contDiffAt_snd.comp p contDiffAt_snd))⟩

theorem powerDatum_bounds (h : PositiveSmooth ψ) (q : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ rangeSet n a b, |powerDatum ψ q p| ≤ C ∧
      (powerDatum ψ q p)⁻¹ ≤ C ∧ ‖fderiv ℝ (powerDatum ψ q) p‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (powerDatum ψ q)) p‖ ≤ C := by
  refine euclidean_datum_bounds (g:=fun p => (powerDatum ψ q p)⁻¹)
    (fun _ hp => (powerDatum_reg h q ha hp).2) ?_
  intro p hp
  obtain ⟨hu,hs⟩ := powerDatum_reg h q ha hp
  exact (hs.continuousAt.inv₀ hu.ne').continuousWithinAt

end ParabolicCurvature.Evolution
