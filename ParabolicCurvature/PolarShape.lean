import ParabolicCurvature.PolarMetric
import ParabolicCurvature.CurvatureParabolic
import ParabolicCurvature.RootRotate

/-! # The shape operator of a radial graph in an orthonormal frame -/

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

variable {σ w d v r : ℝ} {p : Ambient n} {A : Endomorphism n}

/-- The second fundamental form. The last component of the state is
the covariant Hessian plus the radial height times the round metric. -/
def secondMap (σ w d v r : ℝ) (p : Ambient n) (A : Endomorphism n) : Endomorphism n :=
  v⁻¹ • ((w*d) • ContinuousLinearMap.id ℝ _ +
    (2*σ*d/w) • (innerSL ℝ p).smulRight p -
    σ • (A - r • ContinuousLinearMap.id ℝ _))

def shapeMap (σ w d v r : ℝ) (p : Ambient n) (A : Endomorphism n) : Endomorphism n :=
  (factor σ w v p).comp ((secondMap σ w d v r p A).comp (factor σ w v p))

def shapeJet (σ w d v : ℝ) (z : Point n) : Point n :=
  ((z.1.1,1,shapeMap σ w d v z.1.2.1 z.2 z.1.2.2),0)

theorem secondMap_apply (σ w d v r : ℝ) (p : Ambient n) (A : Endomorphism n) (k : Ambient n) :
    secondMap σ w d v r p A k = v⁻¹ • ((w*d) • k +
      (2*σ*d/w * ⟪p,k⟫) • p - σ • (A k - r • k)) := by
  simp only [secondMap,smul_apply,add_apply,
    sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,smul_smul]

theorem shapeMap_inner (σ w d v r : ℝ) (p : Ambient n) (A : Endomorphism n) (h k : Ambient n) :
    ⟪h,shapeMap σ w d v r p A k⟫ =
      ⟪factor σ w v p h,secondMap σ w d v r p A (factor σ w v p k)⟫ := by
  simp only [shapeMap,ContinuousLinearMap.comp_apply,factor_symm]

theorem secondMap_inner (σ w d v r : ℝ) (p : Ambient n) (A : Endomorphism n) (h k : Ambient n) :
    ⟪h,secondMap σ w d v r p A k⟫ =
      (w*d*⟪h,k⟫ + 2*σ*d/w*⟪p,h⟫*⟪p,k⟫ - σ*(⟪h,A k⟫ - r*⟪h,k⟫))/v := by
  rw [secondMap_apply,real_inner_smul_right,inner_sub_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm p h,
    real_inner_smul_right,inner_sub_right,real_inner_smul_right]
  ring

end ParabolicCurvature.Analysis.Polar
