import ParabolicCurvature.PolarRadial
import ParabolicCurvature.DeSitterConcavity

/-! # Affine dependence of the shape operator on the Hessian -/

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

variable {m : CurvedLaw} {w d : ℝ → ℝ} {J : Set ℝ} {f : Point n → ℝ}
open LabelFlow Continuation Space

open Matrix ParabolicCurvature.Evolution

theorem frame_expand {x : Ambient n} {e : Fin n → Ambient n} (he : Newton.Frame x e)
    {k : Ambient n} (hk : ⟪x,k⟫ = 0) : ∑ i, ⟪e i,k⟫ • e i = k := by
  rw [he.expansion,Newton.project,hk,zero_smul,sub_zero]

theorem compression_diagonal {e : Fin n → Ambient n} (hz : z ∈ rootDomain n)
    (he : Newton.Frame (unitNormal z) e) :
    ∃ U : unitary (SqMat n), compression z e = U.val * diagonal (eigen z) * star U.val := by
  obtain ⟨_,_,p,hp,hd⟩ := eigen_frame hz
  let V : SqMat n := Matrix.of fun i j => ⟪p i,e j⟫
  have hV : V ∈ unitary (SqMat n) := by
    constructor
    · ext i j
      have hh := congrArg (fun v => ⟪v,e j⟫) (frame_expand hp (he.normal i))
      simp only [sum_inner,real_inner_smul_left,he.orth] at hh
      simpa only [V,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
        Matrix.of_apply,star_trivial,Matrix.one_apply] using hh
    · ext i j
      have hh := congrArg (fun v => ⟪v,p j⟫) (frame_expand he (hp.normal i))
      simp only [sum_inner,real_inner_smul_left,hp.orth] at hh
      simpa only [V,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
        Matrix.of_apply,star_trivial,Matrix.one_apply,real_inner_comm (p i),real_inner_comm (p j)] using hh
  let U : unitary (SqMat n) := ⟨V,hV⟩
  have heq : rotate p U = e := funext (fun i => frame_expand hp (he.normal i))
  refine ⟨star U,?_⟩
  have ht := compression_rotate z p U
  rw [heq,hd] at ht
  change _ = star U.val * _ * star (star U.val)
  rwa [star_star]

theorem shape_affine (σ w d v r : ℝ) (p : Ambient n) (A B : Endomorphism n)
    {a b : ℝ} (hab : a+b = 1) :
    shapeMap σ w d v r p (a • A + b • B) =
      a • shapeMap σ w d v r p A + b • shapeMap σ w d v r p B := by
  ext k : 1
  simp only [shapeMap,ContinuousLinearMap.comp_apply,secondMap_apply,smul_apply,add_apply,
    map_smul,map_add,map_sub]
  rw [show b = 1-a by linarith]
  module

theorem mix_shape (m : CurvedLaw) (w d : ℝ → ℝ) (x : Ambient n) (r : ℝ) (p : Ambient n)
    (A B : Endomorphism n) {a b : ℝ} (hab : a+b = 1) :
    let j (C : Endomorphism n) : Point n := ((x,r,C),p)
    (shape m w d (j (a • A + b • B))).1.2.2 =
      a • (shape m w d (j A)).1.2.2 + b • (shape m w d (j B)).1.2.2 :=
  shape_affine _ _ _ _ _ _ A B hab


end ParabolicCurvature.Analysis.Polar
