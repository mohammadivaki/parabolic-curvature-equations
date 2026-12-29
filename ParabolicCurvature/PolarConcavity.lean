import ParabolicCurvature.PolarMix

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 215000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}

variable {m : CurvedLaw} {w d : ℝ → ℝ} {J : Set ℝ} {f : Point n → ℝ}
open LabelFlow Continuation Space

open Matrix ParabolicCurvature.Evolution

theorem affine_domain (K : Set (Endomorphism n)) (S : Endomorphism n → Point n)
    (hx : ∀ A B, (S A).1.1 = (S B).1.1)
    (haff : ∀ (A B : Endomorphism n) (a b : ℝ), a+b = 1 → (S (a • A + b • B)).1.2.2 =
        a • (S A).1.2.2 + b • (S B).1.2.2)
    (hk : ∀ A ∈ K, S A ∈ rootDomain n)
    (hi : ∀ A ∈ K, ∀ B, (∀ y : Directions n, ⟪(S A).1.1,y.val⟫ = 0 →
      0 < ⟪y.val,(S B).1.2.2 y.val⟫) → B ∈ K) : Convex ℝ K := by
  intro A hA B hB a b ha hb hab
  refine hi A hA _ (fun y hy => ?_)
  rw [haff A B a b hab,add_apply,smul_apply,smul_apply,inner_add_right,real_inner_smul_right,
    real_inner_smul_right]
  have h₁ := (hk A hA).2.2 y hy
  rw [hx A B] at hy
  have h₂ := (hk B hB).2.2 y hy
  rcases ha.eq_or_lt with he|he
  · rw [← he,zero_mul,zero_add]
    exact mul_pos (by linarith only [hab,he]) h₂
  exact add_pos_of_pos_of_nonneg (mul_pos he h₁) (mul_nonneg hb h₂.le)


theorem power_matrices_of_shape {R : RadialEquation F .deSitterPower}
    (S : Point n → Point n) (B : Ambient n → ℝ → Ambient n → Prop)
    (hK : ∀ x r p A, ((x,r,A),p) ∈ R.Ω ↔ B x r p ∧ S ((x,r,A),p) ∈ rootDomain n)
    (hN : ∀ z, (S z).1.1 = z.1.1) (hV : ∀ z, (S z).1.2.1 = 1)
    (hκ : ∀ z, R.κ z = eigen (S z))
    (hf : ∀ x r p A C, R.v ((x,r,A),p) = R.v ((x,r,C),p) ∧ R.f ((x,r,A),p) = R.f ((x,r,C),p))
    (ha : ∀ x r p A C (a b : ℝ), a+b = 1 →
      (S ((x,r,a • A + b • C),p)).1.2.2 =
        a • (S ((x,r,A),p)).1.2.2 + b • (S ((x,r,C),p)).1.2.2) : R.PowerMatrices := by
  intro x r p j K
  let T (A : Endomorphism n) := S (j A)
  have hk (A) (hA : A ∈ K) : T A ∈ rootDomain n := ((hK x.val r p A).mp hA).2
  have hx (A C) : (T A).1.1 = (T C).1.1 :=
    (hN (j A)).trans (hN (j C)).symm
  have he (A) (hA : A ∈ K) (C) (ht : ∀ y : Directions n, ⟪(T A).1.1,y.val⟫ = 0 →
      0 < ⟪y.val,(T C).1.2.2 y.val⟫) : C ∈ K := by
    refine (hK _ _ _ _).mpr ⟨((hK _ _ _ _).mp hA).1,?_,?_,?_⟩
    · exact (hx A C) ▸ (hk A hA).1
    · rw [hV]; exact one_pos
    · rw [hx A C] at ht
      exact ht
  obtain ⟨L,hL,hA⟩ := affine_compressions K T hk hx (ha x.val r p)
  refine ⟨affine_domain K T hx (ha x.val r p) hk he,L,?_,?_⟩
  · intro A h
    rw [hκ]
    exact hL A h
  · intro A _ C _
    exact ⟨(hf x.val r p A C).1,(hf x.val r p A C).2,fun a b _ _ hab => hA A C a b hab⟩

theorem power_matrices (h : Assumption31i F) (W : Warping w d J)
    (H : RadialSource .deSitterPower w J f) : (radial h W H).PowerMatrices :=
  power_matrices_of_shape (shape .deSitterPower w d)
    (fun x r p => ((x,r,0),p) ∈ base .deSitterPower w J n)
    (fun _ _ _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun x r p A B => ⟨rfl,H.constant x r p A B⟩)
    (fun x r p A B _ _ hab => mix_shape .deSitterPower w d x r p A B hab)

end ParabolicCurvature.Analysis.Polar
