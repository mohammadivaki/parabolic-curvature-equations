import ParabolicCurvature.RayGraph

/-! # The polar support function of a smooth strictly convex body -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.DualSupport

open LabelFlow Continuation Space

variable {n : ℕ} {h : Ambient n → ℝ} {x y : Directions n} {u : ℝ → Ambient n → ℝ}
    {I : Set ℝ} {t : ℝ} {v : Ambient n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 650000


structure Strict (h : Ambient n → ℝ) : Prop where
  smooth : Newton.Smooth h
  jet : ∀ x : Directions n, StrictJet (data h x.val)

def ray (h : Ambient n → ℝ) (x : Directions n) : Directions n :=
  directionOf (inverseGauss h x.val)

def dual (h : Ambient n → ℝ) (w : Ambient n) : ℝ :=
  letI := directions_nonempty n
  ‖inverseGauss h (Function.invFun (ray h) (directionOf w)).val‖⁻¹

theorem dual_scale (h : Ambient n → ℝ) {r : ℝ} (hr : 0 < r) (w : Ambient n) :
    dual h (r • w) = dual h w := by
  by_cases hw : w = 0
  · rw [hw,smul_zero]
  have he := directionOf_pos_smul (mul_pos hr (norm_pos_iff.mpr hw)) (directionOf w)
  rw [← smul_smul,norm_smul_directionOf] at he
  rw [dual,dual,he]

theorem inner_gauss (h : Ambient n → ℝ) (x : Directions n) :
    ⟪inverseGauss h x.val,x.val⟫ = h x.val :=
  gauss_inner (fun _ => h) 0 x

theorem ray_smul (h : Ambient n → ℝ) (x : Directions n) :
    ‖inverseGauss h x.val‖ • (ray h x).val = inverseGauss h x.val :=
  norm_smul_directionOf _

theorem Strict.model (H : Strict h) :
    ∃ B : Ray.Body n, B.s = h ∧ B.Strict :=
  support_model H.smooth H.jet

theorem Strict.pos (H : Strict h) (x : Directions n) : 0 < h x.val :=
  (H.jet x).1

theorem Strict.ne (H : Strict h) (x : Directions n) : inverseGauss h x.val ≠ 0 := by
  intro he
  have hh := inner_gauss h x
  rw [he,inner_zero_left] at hh
  exact (H.pos x).ne hh

theorem Strict.angle (H : Strict h) (x : Directions n) :
    (ray h x).val = ParabolicCurvature.angle (inverseGauss h x.val) := by
  rw [ray,directionOf,dite_eq_right (H.ne x)]
  rfl

theorem Strict.bijective (H : Strict h) : Function.Bijective (ray h) := by
  obtain ⟨B,rfl,hB⟩ := H.model
  have hh := Ray.bijective B hB
  simp only [sub_zero] at hh
  exact hh

theorem Strict.value (H : Strict h) (x : Directions n) :
    dual h (ray h x).val = ‖inverseGauss h x.val‖⁻¹ := by
  have := directions_nonempty n
  rw [dual,direction_unit,Function.leftInverse_invFun H.bijective.1 x]

theorem Strict.dual_pos (H : Strict h) (y : Directions n) : 0 < dual h y.val := by
  obtain ⟨x,rfl⟩ := H.bijective.2 y
  rw [H.value]
  exact inv_pos.mpr (norm_pos_iff.mpr (H.ne x))

theorem Strict.incidence (H : Strict h) (x : Directions n) :
    ⟪(ray h x).val,x.val⟫ = dual h (ray h x).val * h x.val := by
  rw [H.value,H.angle,ParabolicCurvature.angle,real_inner_smul_left,inner_gauss]

theorem Strict.supporting (H : Strict h) (x y : Directions n) :
    ⟪y.val,x.val⟫ ≤ dual h y.val * h x.val := by
  obtain ⟨z,rfl⟩ := H.bijective.2 y
  rw [H.value,H.angle,ParabolicCurvature.angle,real_inner_smul_left]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
  obtain ⟨B,rfl,hB⟩ := H.model
  rw [← B.embedding_support hB]
  have := directions_nonempty n
  exact (Embedding.support_max B.embedding x).2 (mem_range_self z)

theorem Strict.supporting_ambient (H : Strict h) (x : Directions n) (w : Ambient n) :
    ⟪w,x.val⟫ ≤ ‖w‖ * dual h w * h x.val := by
  by_cases hw : w = 0
  · simp [hw]
  have hh := mul_le_mul_of_nonneg_left (H.supporting x (directionOf w)) (norm_nonneg w)
  rw [← real_inner_smul_left,norm_smul_directionOf,← mul_assoc,
    ← dual_scale h (norm_pos_iff.mpr hw) (directionOf w).val,norm_smul_directionOf] at hh
  exact hh

end ParabolicCurvature.Analysis.DualSupport
