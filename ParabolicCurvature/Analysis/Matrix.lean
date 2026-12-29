module

public import ParabolicCurvature.Analysis.Annulus

/-! # The matrix derivative of the extended operator -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti.PDE
open scoped Matrix.Norms.Elementwise

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open LabelFlow Continuation

variable {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {u v : ℝ → Ambient n → ℝ} {I J : Set ℝ} {R : ℝ}

open Radial.SmoothSymbol (sym sym_hessian sym_apply raw_apply)

namespace EK

variable {q : Jet n} {x : Ambient n} {f : Ambient n → ℝ} {K : Set (Point n)}
    {A B : Mat n} {r a b : ℝ} {J : Set (Jet n)}

def linear (G : Point n → ℝ) (q : Jet n) : Bilinear n →L[ℝ] ℝ :=
  ‖q.1‖^2 • ((fderiv ℝ G (model q)).comp (tensor (unit q.1))) +
    (ContinuousLinearMap.apply ℝ ℝ (unit q.1)).comp
      (ContinuousLinearMap.apply ℝ (Dual n) (unit q.1))

theorem linear_apply (G : Point n → ℝ) (q : Jet n) (H : Bilinear n) :
    linear G q H = ‖q.1‖^2 * fderiv ℝ G (model q) (tensor (unit q.1) H) +
      H (unit q.1) (unit q.1) := rfl

theorem variation (x : Ambient n) (t z : ℝ) (p : Ambient n) (A B : Mat n) (r : ℝ) :
    model (x,t,z,p,A + r • B) = model (x,t,z,p,A) +
      r • (‖x‖^2 • tensor (unit x) (sym n B)) := by
  have hh : (z,(0:Dual n),‖x‖^2 • sym n (A + r • B)) =
      (z,(0:Dual n),‖x‖^2 • sym n A) + r • (‖x‖^2 • ((0:ℝ),(0:Dual n),sym n B)) := by
    simp only [map_add,map_smul,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero,smul_add]
    rw [smul_comm r]
  change ((unit x,z,shapeL (unit x) (z,0,‖x‖^2 • sym n (A + r • B))),‖x‖ • p) =
    ((unit x,z,shapeL (unit x) (z,0,‖x‖^2 • sym n A)),‖x‖ • p) +
    r • (‖x‖^2 • ((0,0,shapeL (unit x) (0,0,sym n B)),projection (unit x) (raiseL n 0)))
  rw [hh,map_add (shapeL _),map_smul (shapeL _),map_smul (shapeL _)]
  simp only [map_zero,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]

theorem matrix_rate (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hq : q ∈ domain Ω) (i j : Fin (n+1)) :
    matrixPartialDeriv (operator G q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2 i j =
      linear G q (sym n (Matrix.single i j 1)) := by
  let B : Mat n := Matrix.single i j 1
  let D := ‖q.1‖^2 • tensor (unit q.1) (sym n B)
  have he (r : ℝ) : operator G q.1 q.2.1 q.2.2.1 q.2.2.2.1 (q.2.2.2.2 + r • B) =
      G (model q + r • D) + (sym n q.2.2.2.2 (unit q.1) (unit q.1) +
        r * sym n B (unit q.1) (unit q.1)) := by
    rw [operator,variation,map_add,map_smul]
    rfl
  have hd := ((hg.contDiffAt (ho.mem_nhds hq.2)).differentiableAt
    (by simp)).hasFDerivAt.hasLineDerivAt D
  have hr := ((hasDerivAt_id' (0:ℝ)).mul_const (sym n B (unit q.1) (unit q.1))).const_add
    (sym n q.2.2.2.2 (unit q.1) (unit q.1))
  rw [matrixPartialDeriv_apply]
  change deriv (fun s : ℝ => operator G _ _ _ _ (q.2.2.2.2 + s • B)) 0 = _
  simp_rw [he]
  simpa only [D,B,map_smul,smul_eq_mul,one_mul,linear_apply] using! (hd.add hr).deriv

theorem sym_flip (i j : Fin (n+1)) :
    sym n (Matrix.single i j 1) = sym n (Matrix.single j i 1) := by
  ext v w
  simp only [sym_apply,raw_apply]
  simp [Matrix.single_apply,ite_mul,ite_and]
  ring

theorem sym_sum (v : Ambient n) :
    ∑ i, ∑ j, (v i * v j) • sym n (Matrix.single i j 1) = elementary v v := by
  ext a b
  simp only [sum_apply,smul_apply,smul_eq_mul,sym_apply,raw_apply]
  simp only [Matrix.single_apply,ite_mul,ite_and,one_mul,zero_mul,Finset.sum_ite_irrel,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_const_zero]
  have he (w z : Ambient n) :
      ∑ i, ∑ j, v i * v j * (w i * z j) = ⟪v,w⟫ * ⟪v,z⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Pi.star_apply,star_trivial,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_left_comm (v _ * v _) (2:ℝ)⁻¹,
    mul_add,Finset.sum_add_distrib,← Finset.mul_sum,he,elementary_apply]
  ring

def matrix (G : Point n → ℝ) (q : Jet n) :=
  matrixPartialDeriv (operator G q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2

theorem symmetric (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hq : q ∈ domain Ω) : (matrix G q).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply,matrix,matrix_rate ho hg hq,matrix_rate ho hg hq,sym_flip]

theorem matrix_form (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hq : q ∈ domain Ω) (v : Ambient n) :
    ∑ i, ∑ j, matrix G q i j * v i * v j = linear G q (elementary v v) := by
  rw [← sym_sum]
  simp only [matrix,matrix_rate ho hg hq,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end EK

end ParabolicCurvature.Analysis
