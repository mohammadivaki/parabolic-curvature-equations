import ParabolicCurvature.StructureMonotone
import ParabolicCurvature.EvolutionOperator
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Matrix.Normed

/-! # The eigenvalue inequality and the diagonal of a positive definite matrix -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace ParabolicCurvature

namespace Evolution

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {κ : Fin n → ℝ}

abbrev SqMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def entries (A : SqMat n) : Mat n := fun i j ↦ A i j

/-- Compatibility of a local smooth matrix representative with the
symmetric function of principal curvatures on the positive cone. -/
def IsSpectral (G : Mat n → ℝ) (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ gammaPlus n, ∀ U : unitary (SqMat n),
    G (entries (U.val * diagonal x * star U.val)) = F x

theorem IsSpectral.diagonal_eq {G : Mat n → ℝ} (h : IsSpectral G F)
    (hκ : κ ∈ gammaPlus n) : G (entries (diagonal κ)) = F κ := by
  simpa using h _ hκ 1

theorem unitary_square_doubly (U : unitary (SqMat n)) :
    Matrix.of (fun i j ↦ U.val i j ^ 2) ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ sq_nonneg _,?_,?_⟩
  · intro i
    have hh := congrArg (fun A : SqMat n ↦ A i i) U.property.2
    simpa [star_eq_conjTranspose,Matrix.mul_apply,pow_two] using hh
  intro i
  have hh := congrArg (fun A : SqMat n ↦ A i i) U.property.1
  simpa [star_eq_conjTranspose,Matrix.mul_apply,pow_two] using hh

theorem orthogonal_diagonal (U : unitary (SqMat n)) (x : Fin n → ℝ) :
    (fun i ↦ (U.val * diagonal x * star U.val) i i) =
      Matrix.of (fun i j ↦ U.val i j ^ 2) *ᵥ x := by
  ext i
  rw [Matrix.mul_apply,Matrix.mulVec,dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_diagonal,star_eq_conjTranspose,conjTranspose_apply,star_trivial,
    Matrix.of_apply]
  ring

theorem inverse_of_conjugate (U : unitary (SqMat n)) (hκ : κ ∈ gammaPlus n) :
    (U.val * diagonal κ * star U.val)⁻¹ = U.val * diagonal (fun i ↦ (κ i)⁻¹) * star U.val := by
  have he : diagonal κ * diagonal (fun i ↦ (κ i)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    simp [fun i ↦ (hκ i).ne']
  apply Matrix.inv_eq_right_inv
  calc
    _ = U.val * diagonal κ * (star U.val * U.val) *
        diagonal (fun i ↦ (κ i)⁻¹) * star U.val := by simp only [mul_assoc]
    _ = _ := by rw [U.property.1,mul_one,mul_assoc _ (diagonal κ),he,mul_one,U.property.2]

theorem real_spectral {A : SqMat n} (hA : A.IsHermitian) :
    A = hA.eigenvectorUnitary.val * diagonal hA.eigenvalues * star hA.eigenvectorUnitary.val := by
  simpa [Unitary.conjStarAlgAut_apply,Function.comp_def] using hA.spectral_theorem

theorem inverse_doubly (h : Assumption31i F)
    (hc : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F)) (hκ : κ ∈ gammaPlus n)
    {M : SqMat n} (hm : M ∈ doublyStochastic ℝ (Fin n)) :
    inverseCurvature F κ ≤ inverseCurvature F (M *ᵥ κ) := by
  obtain ⟨w, hw, hws, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hm
  let p : Equiv.Perm (Fin n) → Fin n → ℝ := fun σ ↦ κ ∘ σ
  have hp (σ : Equiv.Perm (Fin n)) : p σ ∈ gammaPlus n := fun _ ↦ hκ _
  have hev (σ : Equiv.Perm (Fin n)) : inverseCurvature F (p σ) = inverseCurvature F κ :=
    congrArg (·⁻¹) (h.symmetric _ (gammaPlus_inv hκ) σ)
  have ht := hc.le_map_sum (fun i _ ↦ hw i) hws (fun σ _ ↦ hp σ)
  simp only [hev,← Finset.sum_smul,hws,one_smul] at ht
  rw [← he,Matrix.sum_mulVec]
  simpa only [smul_mulVec,permMatrix_mulVec,p] using ht

theorem spectral_inverse_le {G : Mat n → ℝ} (hg : IsSpectral G F) (h : Assumption31i F)
    (hc : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    {M : SqMat n} (hm : M.PosDef) :
    (G (entries M⁻¹))⁻¹ ≤ inverseCurvature F (fun i ↦ M i i) := by
  have hx : hm.isHermitian.eigenvalues ∈ gammaPlus n := hm.eigenvalues_pos
  rw [real_spectral hm.isHermitian,inverse_of_conjugate _ hx,hg _ (gammaPlus_inv hx),
    orthogonal_diagonal]
  exact inverse_doubly h hc hx (unitary_square_doubly _)

end Evolution

end ParabolicCurvature
