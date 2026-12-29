import ParabolicCurvature.DualSpectral
import ParabolicCurvature.PolarInverseShape

/-! # Concavity in the dual support Hessian -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}

open Matrix ParabolicCurvature.Evolution
open Short (projection)

theorem inverse_concavity (hF : Assumption31i F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (K : Set (Endomorphism n)) (S : Endomorphism n → Point n)
    (hx : ∀ A B, (S A).1.1 = (S B).1.1)
    (haff : ∀ (A B : Endomorphism n) (a b : ℝ), a+b = 1 → (S (a • A + b • B)).1.2.2 =
        a • (S A).1.2.2 + b • (S B).1.2.2)
    (hk : ∀ A ∈ K, S A ∈ rootDomain n)
    (hK : ∀ A ∈ K, ∀ B, (∀ y : Directions n, ⟪(S A).1.1,y.val⟫ = 0 →
      0 < ⟪y.val,(S B).1.2.2 y.val⟫) → B ∈ K)
    (g : Endomorphism n → ℝ)
    (hg : ∀ A ∈ K, ∃ v f : ℝ, 0 < v ∧ ∀ B ∈ K,
      g B = v * (evalShape (inverseCurvature F) (S B) - f)) :
    ConcaveOn ℝ K g := by
  have hc := affine_domain K S hx haff hk hK
  obtain ⟨L,he,hl⟩ := affine_compressions K S hk hx haff
  refine ⟨hc,?_⟩
  intro A hA B hB a b ha hb hab
  let C := a • A + b • B
  have hC : C ∈ K := hc hA hB ha hb hab
  obtain ⟨U,hU⟩ := he C hC
  obtain ⟨V,hV⟩ := he A hA
  obtain ⟨W,hW⟩ := he B hB
  let d (M : Endomorphism n) := fun i => (star U.val * L M * U.val) i i
  obtain ⟨h₁,h₁'⟩ := inverse_diagonal_bound hF hi (eigen_frame (hk A hA)).1 U V hV
  obtain ⟨h₂,h₂'⟩ := inverse_diagonal_bound hF hi (eigen_frame (hk B hB)).1 U W hW
  have hd : a • d A + b • d B = eigen (S C) := by
    have hi : d C = eigen (S C) := by
      funext i
      unfold d
      rw [hU,← mul_assoc,← mul_assoc,U.property.1,one_mul,mul_assoc,U.property.1,
        mul_one,Matrix.diagonal_apply_eq]
    rw [← hi]
    have hv : L C = a • L A + b • L B := hl A B a b hab
    funext i
    simp [d,hv,mul_add,add_mul]
  have hf : a * inverseCurvature F (eigen (S A)) + b * inverseCurvature F (eigen (S B)) ≤ inverseCurvature F (eigen (S C)) := by
    rw [← hd]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁' ha)
      (mul_le_mul_of_nonneg_left h₂' hb)).trans (hi.2 h₁ h₂ ha hb hab)

  obtain ⟨v,f,hv,hg'⟩ := hg C hC
  change a * g A + b * g B ≤ g C
  rw [hg' _ hA,hg' _ hB,hg' _ hC]
  unfold evalShape
  linear_combination mul_le_mul_of_nonneg_left hf hv.le - v * f * hab

def responseMap (σ w v s h : ℝ) (x y p : Ambient n) (A : Endomorphism n) : Endomorphism n :=
  let Q := unfactor σ w v p
  let L := (projection x).comp Q
  (s*h*v/w^2) • Q.comp ((projection x).comp (A.comp ((projection y).comp L)))

def responseJet (σ w v s h : ℝ) (x y p : Ambient n) (A : Endomorphism n) : Point n :=
  ((x,1,responseMap σ w v s h x y p A),0)

theorem response_apply (σ w v s h : ℝ) (x y p : Ambient n) (A : Endomorphism n) (k : Ambient n) :
    responseMap σ w v s h x y p A k =
      (s*h*v/w^2) • unfactor σ w v p
        (projection x (A (projection y (projection x (unfactor σ w v p k))))) := by
  simp only [responseMap,smul_apply,ContinuousLinearMap.comp_apply]

theorem inverse_affine (σ w v s h : ℝ) (x y p : Ambient n) (A B : Endomorphism n)
    (a b : ℝ) : responseMap σ w v s h x y p (a • A + b • B) =
      a • responseMap σ w v s h x y p A + b • responseMap σ w v s h x y p B := by
  ext k : 1
  simp only [response_apply,smul_apply,add_apply,map_add,map_smul]
  module

theorem inverse_line (σ w v s h : ℝ) (x y p : Ambient n) (A : Endomorphism n)
    (k : Ambient n) (hk : ⟪y,k⟫ = 0) (t : ℝ) :
    let l := unfactor σ w v p (projection x k)
    responseJet σ w v s h x y p (A + t • (innerSL ℝ k).smulRight k) =
      responseJet σ w v s h x y p A + (s*h*v/w^2*t) • increment l l := by
  dsimp only
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · simp [responseJet,increment]
  · simp [responseJet,increment]
  · have he : projection y k = k := by rw [Short.projection_apply,Newton.project,hk,zero_smul,sub_zero]
    ext u : 1
    simp only [responseJet,increment,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      response_apply,add_apply,smul_apply,map_add,map_smul,ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply,projection_inner,he,unfactor_symm]
    module
  · simp [responseJet,increment]

end ParabolicCurvature.Analysis.Polar
