import ParabolicCurvature.TangentBounds

/-! # Bounds for the geometric second jet from bounds on radii and height -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open scoped RealInnerProductSpace
namespace Analysis

variable {n : ℕ} {a b d D : ℝ} {s : Ambient n → ℝ} {x : Directions n}
    {r : Fin n → ℝ}

theorem shape_expansion (h : Radii (data s x.val) r) :
    ∃ e : Fin n → Ambient n, Newton.Frame x.val e ∧
      ∀ v, (data s x.val).1.2.2 v = ∑ i, (⟪e i,v⟫ * r i) • e i := by
  obtain ⟨_,e,he,hf⟩ := h
  change Newton.Frame x.val e at he
  have ha (i j) : ⟪e i,(data s x.val).1.2.2 (e j)⟫ = if i = j then r i else 0 :=
    congrFun (congrFun hf i) j
  refine ⟨e,he,fun v => ?_⟩
  let A := (data s x.val).1.2.2
  have hn : ⟪x.val,A v⟫ = 0 := by
    simp only [A,data,Short.state,Short.shape_jet,Newton.ambientR]
    exact Newton.project_normal he.unit _
  have hp : A (Newton.project x.val v) = A v := by
    have hh : Newton.project x.val (Newton.project x.val v) = Newton.project x.val v := by
      nth_rw 1 [Newton.project]
      rw [Newton.project_normal he.unit,zero_smul,sub_zero]
    simp only [A,data,Short.state,Short.shape_jet,Newton.ambientR,hh]
  have hi (i : Fin n) : ⟪e i,A v⟫ = ⟪e i,v⟫ * r i := by
    rw [← hp, ← he.expansion v, map_sum,inner_sum]
    simp [A,map_smul,real_inner_smul_right,ha,mul_ite]
  have hh := he.expansion (A v)
  simp only [hi,Newton.project,hn,zero_smul,sub_zero] at hh
  exact hh.symm

theorem shape_bound (h : Radii (data s x.val) r) (hD : 0 < D) (hr : ∀ i, r i ≤ D) :
    ‖(data s x.val).1.2.2‖ ≤ n * D := by
  obtain ⟨e,he,hv⟩ := shape_expansion h
  have hu (i : Fin n) : ‖e i‖ = 1 := by
    have hh := he.orth i i
    rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at hh
    nlinarith [norm_nonneg (e i)]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [hv]
  refine (norm_sum_le _ _).trans ?_
  have hi (i) : ‖(⟪e i,v⟫ * r i) • e i‖ ≤ D * ‖v‖ := by
    rw [norm_smul,hu,mul_one,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (h.1 i),mul_comm]
    have hi := abs_real_inner_le_norm (e i) v
    rw [hu,one_mul] at hi
    exact mul_le_mul (hr i) hi (abs_nonneg _) hD.le
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
    using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hi i)

def compactRegion (n : ℕ) (a b d D : ℝ) :=
  Metric.closedBall (0 : Point n) (1 + n * D + 2*b) ∩ {z | controlled a b d z}

theorem compactRegion_compact (n : ℕ) (a b d D : ℝ) : IsCompact (compactRegion n a b d D) :=
  (isCompact_closedBall _ _).inter_right (controlled_closed _ _ _ _)

theorem compactRegion_mem (ha : 0 < a) (hD : 0 < D)
    (hs : s x.val ∈ Icc a b) (hx : ‖position (data s x.val)‖ ∈ Icc a b)
    (h : Radii (data s x.val) r) (hr : ∀ i, r i ∈ Icc d D) :
    data s x.val ∈ compactRegion n a b d D := by
  refine ⟨?_,unit_norm x,hs.1,hx,radii_lower h (fun i => (hr i).1)⟩
  have hp := ha.trans_le hs.1
  have hb := hp.trans_le hs.2
  have hk : 0 ≤ (n:ℝ) * D := by positivity
  have hy : ‖(data s x.val).2‖ ≤ 2*b := by
    have he : (data s x.val).2 = position (data s x.val) - s x.val • x.val := by
      rw [position_data,add_sub_cancel_left]
    rw [he]
    have h₁ := norm_sub_le (position (data s x.val)) (s x.val • x.val)
    rw [norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos hp] at h₁
    linarith [hs.2,hx.2]
  have hz : ‖(data s x.val).1.2.1‖ ≤ b := by
    change ‖s x.val‖ ≤ b
    rw [Real.norm_eq_abs,abs_of_pos hp]
    exact hs.2
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  have hh : ‖(data s x.val).1.1‖ = 1 := unit_norm x
  have hm := shape_bound h hD (fun i => (hr i).2)
  exact max_le (max_le (by linarith) (max_le (by linarith) (by linarith))) (by linarith)

end Analysis
end ParabolicCurvature
