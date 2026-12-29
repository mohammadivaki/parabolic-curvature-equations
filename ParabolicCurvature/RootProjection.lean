import ParabolicCurvature.RootDomain
import ChristoffelMinkowski.ShortDensity

/-! # The self-adjoint tangent operator on an open set of jets -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {L : Law}
    {z : Point n} {r : Fin n → ℝ} {e : Fin n → Ambient n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {k : ℕ}

private def dualMap (n : ℕ) : Short.Endomorphism n →L[ℝ] Short.Endomorphism n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ContinuousLinearMap.adjoint A
      map_add' := fun A B ↦ map_add _ _ _
      map_smul' := fun t A ↦ by simp }

def tangentOperator (z : Point n) : Short.Endomorphism n :=
  let P := Short.projection (unitNormal z)
  P.comp (((2:ℝ)⁻¹ • (z.1.2.2 + dualMap n z.1.2.2)).comp P)

def tangentState (z : Point n) : Short.State n :=
  (unitNormal z,z.1.2.1,tangentOperator z)

theorem tangentState_smooth (hz : z ∈ rootDomain n) :
    ContDiffAt ℝ ∞ tangentState z := by
  have hp := (projection_cd n).contDiffAt.comp z (root_normal_smooth hz)
  have he : ContDiffAt ℝ ∞ (fun w : Point n ↦ w.1.2.2) z := contDiffAt_fst.snd.snd
  have hd := (dualMap n).contDiff.contDiffAt.comp z he
  have hu : ContDiffAt ℝ ∞ tangentOperator z :=
    hp.clm_comp (((contDiffAt_const (c:=(2:ℝ)⁻¹)).smul (he.add hd)).clm_comp hp)
  exact (root_normal_smooth hz).prodMk (contDiffAt_fst.snd.fst.prodMk hu)

theorem tangentOperator_components (he : Newton.Frame (unitNormal z) e) :
    Newton.Components (unitNormal z) e (tangentOperator z) (Evolution.entries (compression z e)) := by
  refine ⟨fun v ↦ Newton.project_normal he.unit _,?_⟩
  intro v i
  simp only [tangentOperator,ContinuousLinearMap.comp_apply,Short.projection_apply,
    he.project_inner,smul_apply,add_apply,real_inner_smul_right,inner_add_right]
  change (2:ℝ)⁻¹ * (⟪e i,z.1.2.2 (Newton.project (unitNormal z) v)⟫ +
    ⟪e i,(ContinuousLinearMap.adjoint z.1.2.2) (Newton.project (unitNormal z) v)⟫) = _
  rw [ContinuousLinearMap.adjoint_inner_right,← he.expansion v]
  simp only [map_sum,map_smul,inner_sum,real_inner_smul_right,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (e j) (z.1.2.2 (e i))]
  simp only [Evolution.entries,compression,Matrix.of_apply]
  ring

end Analysis

end ParabolicCurvature
