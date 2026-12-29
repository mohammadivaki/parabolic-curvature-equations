import ParabolicCurvature.CurvatureSupport

/-! # Variations of the tangent part of a support jet -/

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
set_option maxHeartbeats 600000

def increment (v w : Ambient n) : Point n := ((0,0,(innerSL ℝ w).smulRight v),0)

theorem increment_sum (e : Fin n → Ambient n) (a : Fin n → ℝ) :
    increment (∑ i, a i • e i) (∑ i, a i • e i) =
      ∑ i, ∑ j, (a i * a j) • increment (e i) (e j) := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;>
    simp only [increment,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_zero,Finset.sum_const_zero]
  ext1 v
  simp only [ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,sum_inner,
    real_inner_smul_left,sum_apply,smul_apply,
    Finset.sum_mul,Finset.sum_smul,Finset.smul_sum,smul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [show (a j * ⟪e j,v⟫) * a i = a i * a j * ⟪e j,v⟫ by ring]

def axisSym (i j : Fin n) : Evolution.SqMat n := Matrix.of fun k l ↦
  (((if i = k then 1 else 0) * (if j = l then 1 else 0)) +
    ((if i = l then 1 else 0) * (if j = k then 1 else 0))) / (2:ℝ)

theorem axisSym_hermitian (i j : Fin n) : (axisSym i j).IsHermitian := by
  ext k l
  simp [axisSym,add_comm]

theorem compression_increment (he : Newton.Frame (unitNormal z) e)
    (i j : Fin n) (t : ℝ) :
    compression (z + t • increment (e i) (e j)) e = compression z e + t • axisSym i j := by
  ext k l
  simp only [compression,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    increment,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    inner_add_right,real_inner_smul_right,he.orth,axisSym]
  simp only [eq_comm (a:=k) (b:=i),eq_comm (a:=l) (b:=i)]
  ring

theorem axisSym_update (r : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    diagonal r + t • axisSym i i = diagonal (coordLine r i t) := by
  ext k l
  by_cases hk : i = k
  · subst k
    by_cases hl : i = l
    · subst l; simp [axisSym,coordLine]
    simp [axisSym,coordLine,hl]
  by_cases hkl : k = l
  · subst l
    simp [axisSym,coordLine,hk]
  simp [axisSym,coordLine,hk,hkl]

theorem increment_normal (z : Point n) (v w : Ambient n) (t : ℝ) :
    unitNormal (z + t • increment v w) = unitNormal z := by
  simp [unitNormal,increment]

theorem increment_prescribed (z : Point n) (v w : Ambient n) (t : ℝ) :
    let y := z + t • increment v w
    (y.1.2.1,position y,y.1.1) = (z.1.2.1,position z,z.1.1) := by
  simp [position,increment]

theorem tendsto_increment (z : Point n) (Y : Point n) :
    Tendsto (fun t : ℝ ↦ z + t • Y) (𝓝 0) (𝓝 z) := by
  have hc : Continuous (fun t : ℝ ↦ z + t • Y) := continuous_const.add (continuous_id.smul continuous_const)
  have ht := hc.tendsto 0
  rw [show (0:ℝ) • Y = 0 from zero_smul ℝ Y,add_zero] at ht
  exact ht

theorem derivative_increment (hg : DifferentiableAt ℝ G z) (Y : Point n) :
    HasDerivAt (fun t : ℝ ↦ G (z + t • Y)) (fderiv ℝ G z Y) 0 := by
  have hd := ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add z
  rw [one_smul] at hd
  exact hg.hasFDerivAt.comp_hasDerivAt_of_eq _ hd (by rw [show (0:ℝ) • Y = 0 from zero_smul ℝ Y,add_zero])

end Analysis

end ParabolicCurvature
