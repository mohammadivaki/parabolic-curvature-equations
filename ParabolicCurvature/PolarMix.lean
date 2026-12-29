import ParabolicCurvature.PolarAffine

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 185000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}

variable {m : CurvedLaw} {w d : ℝ → ℝ} {J : Set ℝ} {f : Point n → ℝ}
open LabelFlow Continuation Space

open Matrix ParabolicCurvature.Evolution


theorem compression_affine {A B C : Point n} (e : Fin n → Ambient n)
    {a b : ℝ} (heq : C.1.2.2 = a • A.1.2.2 + b • B.1.2.2) :
    compression C e = a • compression A e + b • compression B e := by
    ext i k
    simp only [compression,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,heq,
      add_apply,smul_apply,inner_add_right,
      real_inner_smul_right,smul_eq_mul]
    ring

theorem affine_compressions (K : Set (Endomorphism n)) (S : Endomorphism n → Point n)
    (hK : ∀ A ∈ K, S A ∈ rootDomain n)
    (hx : ∀ A B, (S A).1.1 = (S B).1.1)
    (haff : ∀ (A B : Endomorphism n) (a b : ℝ), a+b = 1 → (S (a • A + b • B)).1.2.2 =
        a • (S A).1.2.2 + b • (S B).1.2.2) :
    ∃ L : Endomorphism n → SqMat n,
      (∀ A ∈ K, ∃ V : unitary (SqMat n), L A = V.val * diagonal (eigen (S A)) * star V.val) ∧
        ∀ (A B : Endomorphism n) (a b : ℝ), a+b = 1 → L (a • A + b • B) = a • L A + b • L B := by
  by_cases hk : K.Nonempty
  · obtain ⟨C,hC⟩ := hk
    obtain ⟨e,he⟩ := root_frame (hK C hC)
    have hh (A : Endomorphism n) : Newton.Frame (unitNormal (S A)) e := by
      unfold unitNormal at he ⊢
      rw [hx A C]
      exact he
    exact ⟨fun A => compression (S A) e,fun A hA => compression_diagonal
      (hK A hA) (hh A),fun A B a b hab => compression_affine (A:=S A) (B:=S B) (C:=S (a • A + b • B)) e (haff A B a b hab)⟩
  exact ⟨0,fun A hA => (hk ⟨A,hA⟩).elim,by intros; simp⟩

end ParabolicCurvature.Analysis.Polar
