import ParabolicCurvature.RootDomain

/-! # The tangent form of a positive jet -/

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

theorem root_frame (hz : z ∈ rootDomain n) :
    ∃ a : Fin n → Ambient n, Newton.Frame (unitNormal z) a := by
  let u : Directions n := ⟨unitNormal z, by simp [root_normal_unit hz]⟩
  have hn : Module.finrank ℝ (Tangent u) = n := by
    have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
    have he := (ℝ ∙ u.val).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu,finrank_euclideanSpace,Fintype.card_fin] at he
    unfold Tangent
    omega
  let B := (stdOrthonormalBasis ℝ (Tangent u)).reindex (finCongr hn)
  have hp (i) : ⟪u.val,(B i).val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B i).prop
  refine ⟨fun i ↦ (B i).val,root_normal_unit hz,hp,B.inner_eq_ite,?_⟩
  intro y
  let v : Tangent u := ⟨Newton.project u.val y, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (Newton.project_normal (unit_norm u) y)⟩
  have he (i) : ⟪B i,v⟫ = ⟪(B i).val,y⟫ := by
    change ⟪(B i).val,Newton.project u.val y⟫ = _
    rw [Newton.project,inner_sub_right,real_inner_smul_right,
      real_inner_comm u.val (B i).val,hp i,mul_zero,sub_zero]
  have h := B.sum_repr' v
  simp only [he] at h
  simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower] using!
    congrArg (fun w : Tangent u ↦ w.val) h

theorem root_compression_positive (hz : z ∈ rootDomain n) (he : Newton.Frame (unitNormal z) e) : (compression z e).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [compression,add_comm]
  intro a ha
  let v := ∑ i, a i • e i
  have hn : v ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    intro hv
    have hh := congrArg (fun w : Ambient n ↦ ⟪e i,w⟫) hv
    apply hi
    simpa [v,inner_sum,real_inner_smul_right,he.orth] using hh
  have hp := norm_pos_iff.mpr hn
  let u : Directions n := ⟨‖v‖⁻¹ • v, by simp [norm_smul,hp.ne']⟩
  have ht : ⟪z.1.1,u.val⟫ = 0 := by
    have hh : ⟪unitNormal z,v⟫ = 0 := by
      simp [v,inner_sum,real_inner_smul_right,he.normal]
    rw [unitNormal,real_inner_smul_left] at hh
    have hv := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hz.1))
    exact (real_inner_smul_right _ _ _).trans (by rw [hv,mul_zero])
  have hs := hz.2.2 u ht
  change 0 < ⟪‖v‖⁻¹ • v,z.1.2.2 (‖v‖⁻¹ • v)⟫ at hs
  rw [map_smul,real_inner_smul_right,real_inner_smul_left] at hs
  have hw := pos_of_mul_pos_right (pos_of_mul_pos_right hs (inv_pos.mpr hp).le) (inv_pos.mpr hp).le
  unfold v at hw
  rw [compression_quadratic] at hw
  convert hw using 1
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end Analysis

end ParabolicCurvature
