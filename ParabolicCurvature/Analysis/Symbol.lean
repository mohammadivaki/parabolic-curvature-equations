module

public import ParabolicCurvature.Analysis.Jets

/-! # The angular linearization of a smooth speed -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite


abbrev Rate (n : ℕ) := Point n →L[ℝ] ℝ

def lowerMap (x : Ambient n) : Lower n →L[ℝ] Point n :=
  ((0 : Lower n →L[ℝ] Ambient n).prod ((ContinuousLinearMap.fst ℝ ℝ (Dual n)).prod
    (0 : Lower n →L[ℝ] Endomorphism n))).prod
    (((projection x).comp (raiseL n)).comp (ContinuousLinearMap.snd ℝ ℝ (Dual n)))

def coefficients (x : Ambient n) (D : Rate n) : Coeff n := D.comp (lowerMap x)

def tensor (x : Ambient n) : Bilinear n →L[ℝ] Point n :=
  (lift x).comp ((ContinuousLinearMap.inr ℝ ℝ (Dual n × Bilinear n)).comp
    (ContinuousLinearMap.inr ℝ (Dual n) (Bilinear n)))

def elementary (v w : Ambient n) : Bilinear n := (innerSL ℝ v).smulRight (innerSL ℝ w)

def symbol (x : Ambient n) (D : Rate n) : Short.Array n :=
  fun i j => D (tensor x (elementary (Newton.axes n i) (Newton.axes n j)))

theorem elementary_apply (u v a b : Ambient n) :
    elementary u v a b = ⟪u,a⟫ * ⟪v,b⟫ := rfl

theorem decompose (H : Bilinear n) :
    H = ∑ i, ∑ j, H (Newton.axes n i) (Newton.axes n j) • elementary (Newton.axes n i) (Newton.axes n j) := by
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  conv_lhs =>
    rw [← (Newton.axes n).sum_repr' a,← (Newton.axes n).sum_repr' b]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    elementary_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem contract (x : Ambient n) (D : Rate n) (H : Bilinear n) :
    contraction (symbol x D) H = D (tensor x H) := by
  conv_rhs => rw [decompose H]
  simp only [contraction_apply,symbol,map_sum,map_smul,smul_eq_mul,Newton.axes,
    EuclideanSpace.basisFun_apply,mul_comm]

theorem raise_inner (v : Ambient n) : raiseL n (innerSL ℝ v) = v := by
  apply ext_inner_left ℝ
  intro b
  rw [raiseL_apply,Newton.raise_inner,real_inner_comm v b]
  rfl

theorem tensor_apply (x : Ambient n) (H : Bilinear n) :
    tensor x H =
      ((0,0,(projection x).comp (((raiseL n).comp H).comp (projection x))),0) := by
  change ((0,0,shape x (0,0,H)),projection x (raiseL n 0)) = _
  simp [shape]
  ext1 a
  simp

theorem principal_value (x : Ambient n) (D : Rate n) (v : Ambient n) :
    (Matrix.of (symbol x D)).toQuadraticForm' v =
      D ((0,0,(innerSL ℝ (projection x v)).smulRight (projection x v)),0) := by
  have he : (Matrix.of (symbol x D)).toQuadraticForm' v =
      contraction (symbol x D) (elementary v v) := by
    simp only [Matrix.toQuadraticForm'_apply_eq_sum_sum,Matrix.of_apply,contraction_apply,
      elementary_apply,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,one_mul]
  rw [he,contract,tensor_apply]
  congr 5
  ext1 a
  have h : ⟪v,projection x a⟫ = ⟪projection x v,a⟫ := by
    simp only [projection_apply,Newton.project,inner_sub_left,inner_sub_right,
      real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm x v,mul_comm]
  simp only [ContinuousLinearMap.comp_apply,elementary,ContinuousLinearMap.smulRight_apply,
    map_smul,raise_inner,innerSL_apply_apply,h]

theorem correction (x : Ambient n) (D : Rate n) (f : Ambient n → ℝ) :
    D (delta f x) = angular (symbol x D) f x + coefficients x D (lower f x) := by
  have hi : contraction (symbol x D) (innerSL ℝ) = Short.trace (symbol x D) := by
    have h (v w : Ambient n) : (innerSL ℝ : Bilinear n) v w = ⟪v,w⟫ := rfl
    simp [contraction_apply,Short.trace,h,EuclideanSpace.inner_single_left]
  rw [angular,← hi,contract,contract,mul_comm (D _),← smul_eq_mul,← map_smul,← map_add]
  change _ = _ + D (lowerMap x (lower f x))
  rw [← map_add]
  apply congrArg D
  rw [tensor_apply,tensor_apply]
  change ((0,f x,shape x (jet f x)),slope f x) =
    _ + ((0,f x,0),slope f x)
  simp only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,zero_add,add_zero]
  congr 3
  ext1 v
  have hi' (v : Ambient n) : raiseL n ((innerSL ℝ : Bilinear n) v) = v := raise_inner _
  simp only [shape,jet,ContinuousLinearMap.comp_apply,add_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_add,map_smul,hi']

end ParabolicCurvature.Analysis
