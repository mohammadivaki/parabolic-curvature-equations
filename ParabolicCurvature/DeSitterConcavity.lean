import ParabolicCurvature.CurvedRadial
import ParabolicCurvature.CurvatureConcavity
import ParabolicCurvature.DirectStructure

/-! # Concavity of the radial operator with the first derivatives fixed -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

open Real Evolution

variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ}

namespace Analysis
namespace RadialEquation

variable {R : RadialEquation F .deSitterPower} {ψ : Ambient (n+1) → ℝ} {c q : ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

open Matrix
open Short (Endomorphism)

private theorem diagonal_bound (hF : Assumption39 F)
    {A : SqMat n} {κ : Fin n → ℝ} (hκ : κ ∈ gammaPlus n)
    (U V : unitary (SqMat n)) (he : A = V.val * diagonal κ * star V.val) :
    let d := fun i => (star U.val * A * U.val) i i
    d ∈ gammaPlus n ∧ F κ ≤ F d := by
  let W := star U * V
  have hh : star U.val * A * U.val = W.val * diagonal κ * star W.val := by
    rw [he]
    change _ = (star U.val * V.val) * diagonal κ * star (star U.val * V.val)
    simp only [star_mul,star_star,mul_assoc]
  dsimp only
  rw [hh,orthogonal_diagonal]
  have hw := unitary_square_doubly W
  refine ⟨?_,spectral_doubly hF.symmetric hF.concave hκ hw⟩
  intro i
  have hpos : ∃ j, 0 < W.val i j ^ 2 := by
    by_contra! h
    have hz : (∑ j, W.val i j ^ 2) ≤ 0 := Finset.sum_nonpos fun j _ => h j
    have heq : ∑ j, W.val i j ^ 2 = 1 := sum_row_of_mem_doublyStochastic hw i
    linarith
  obtain ⟨j,hj⟩ := hpos
  exact Finset.sum_pos' (fun k _ => mul_nonneg (sq_nonneg _) (hκ k).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (hκ _)⟩

/-- At fixed angle, height and slope the metric does not depend on the
Hessian. In a fixed orthonormal frame the shape matrix is affine in
the Hessian. The tilt and the prescribed value are fixed on each fiber. -/
def PowerMatrices (R : RadialEquation F .deSitterPower) : Prop :=
  ∀ x : Directions n, ∀ r : ℝ, ∀ p : Ambient n,
    let j (A : Endomorphism n) : Point n := ((x.val,r,A),p)
    let K := {A : Endomorphism n | j A ∈ R.Ω}
    Convex ℝ K ∧ ∃ L : Endomorphism n → SqMat n,
      (∀ A ∈ K, ∃ V : unitary (SqMat n), L A = V.val * diagonal (R.κ (j A)) * star V.val) ∧
      ∀ A ∈ K, ∀ B ∈ K, R.v (j A) = R.v (j B) ∧ R.f (j A) = R.f (j B) ∧
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          L (a • A + b • B) = a • L A + b • L B

theorem PowerMatrices.concave (H : R.PowerMatrices) (hF : Assumption39 F) : Concave R.G R.Ω := by
  intro x r p
  let j (A : Endomorphism n) : Point n := ((x.val,r,A),p)
  let K := {A : Endomorphism n | j A ∈ R.Ω}
  obtain ⟨hk,L,he,hl⟩ := H x r p
  refine ⟨hk,?_⟩
  intro A hA B hB a b ha hb hab
  let C := a • A + b • B
  have hC : C ∈ K := hk hA hB ha hb hab
  obtain ⟨U,hU⟩ := he C hC
  obtain ⟨V,hV⟩ := he A hA
  obtain ⟨W,hW⟩ := he B hB
  let d (M : Endomorphism n) := fun i => (star U.val * L M * U.val) i i
  obtain ⟨h₁,h₁'⟩ := diagonal_bound hF (R.convex (j A) hA) U V hV
  obtain ⟨h₂,h₂'⟩ := diagonal_bound hF (R.convex (j B) hB) U W hW
  have hd : a • d A + b • d B = R.κ (j C) := by
    have hi : d C = R.κ (j C) := by
      funext i
      unfold d
      rw [hU,← mul_assoc,← mul_assoc,U.property.1,one_mul,mul_assoc,U.property.1,
        mul_one,Matrix.diagonal_apply_eq]
    rw [← hi]
    have hv : L C = a • L A + b • L B := (hl A hA B hB).2.2 _ _ ha hb hab
    funext i
    simp [d,hv,mul_add,add_mul]
  have hf : a * F (R.κ (j A)) + b * F (R.κ (j B)) ≤ F (R.κ (j C)) := by
    rw [← hd]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁' ha)
      (mul_le_mul_of_nonneg_left h₂' hb)).trans (hF.concave.2 h₁ h₂ ha hb hab)
  change a * R.G (j A) + b * R.G (j B) ≤ R.G (j C)
  have hc : ∀ D ∈ K, R.G (j D) = R.v (j C) * (F (R.κ (j D)) - R.f (j C)) := by
    intro D hD
    have hv : R.v (j D) = R.v (j C) := (hl D hD C hC).1
    have hd' : R.f (j D) = R.f (j C) := (hl D hD C hC).2.1
    rw [R.equation _ hD,hv,hd']
    simp [CurvedLaw.σ,CurvedLaw.law,Law.speed]
    ring
  rw [hc _ hA,hc _ hB,hc _ hC]
  have ht := mul_le_mul_of_nonneg_left hf (R.tilt _ hC).le
  linear_combination ht - R.v (j C) * R.f (j C) * hab

end RadialEquation
end Analysis
end ParabolicCurvature
