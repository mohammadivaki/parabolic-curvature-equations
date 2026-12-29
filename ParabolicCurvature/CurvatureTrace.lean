import ParabolicCurvature.StructureMonotone
import Mathlib.Algebra.Group.Fin.Basic

/-! # The trace bounds in Lemma 5.2 and the de Sitter alternative -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {κ : Fin n → ℝ} {c C : ℝ}

theorem Assumption31i.dimension_pos (h : Assumption31i F) : 0 < (n : ℝ) :=
  (h.positive _ (show (fun _ ↦ 1) ∈ gammaPlus n from fun _ ↦ one_pos)).trans_eq h.normalized

/-- Average the cyclic permutations of the curvature vector. -/
theorem Assumption31i.mean_le (h : Assumption31i F) (hf : ConvexOn ℝ (gammaPlus n) F)
    (hκ : κ ∈ gammaPlus n) : ∑ i, κ i ≤ F κ := by
  have hn := h.dimension_pos
  have hn' : 0 < n := by exact_mod_cast hn
  let : NeZero n := ⟨hn'.ne'⟩
  let p : Fin n → Fin n → ℝ := fun i ↦ κ ∘ Equiv.addLeft i
  have hp (i : Fin n) : p i ∈ gammaPlus n := fun _ ↦ hκ _
  have hw : (∑ _ : Fin n, (n:ℝ)⁻¹) = 1 := by simp [hn.ne']
  have hv := hf.map_sum_le (fun _ _ ↦ (inv_pos.mpr hn).le) hw (fun i _ ↦ hp i)
  have he : (∑ i, (n:ℝ)⁻¹ • p i) = ((n:ℝ)⁻¹ * ∑ i, κ i) • (fun _ ↦ (1:ℝ)) := by
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,mul_one,← Finset.mul_sum]
    exact congrArg ((n:ℝ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addRight j) κ)
  have hu : 0 < ∑ i, κ i := Finset.sum_pos (fun i _ ↦ hκ i) Finset.univ_nonempty
  have hf' (i : Fin n) : F (p i) = F κ := h.symmetric _ hκ _
  rw [he,h.homogeneous _ (fun _ ↦ one_pos) _ (mul_pos (inv_pos.mpr hn) hu),h.normalized] at hv
  simp only [hf',smul_eq_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  field_simp at hv
  exact hv

theorem Assumption31i.upper_curvature_convex (h : Assumption31i F)
    (hf : ConvexOn ℝ (gammaPlus n) F) (hκ : κ ∈ gammaPlus n) (hF : F κ ≤ C)
    (i : Fin n) : κ i ≤ C :=
  (Finset.single_le_sum (f:=κ) (fun j _ ↦ (hκ j).le) (Finset.mem_univ i)).trans
    ((h.mean_le hf hκ).trans hF)

theorem Assumption31i.square_le (h : Assumption31i F)
    (hf : ConvexOn ℝ (gammaPlus n) F) (hκ : κ ∈ gammaPlus n) :
    (∑ i, partialCurvature F κ i * κ i ^ 2) ≤ F κ ^ 2 := by
  calc
    _ ≤ (∑ i, partialCurvature F κ i * κ i) * F κ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (h.upper_curvature_convex hf hκ le_rfl i)
        (mul_pos (h.elliptic _ hκ i) (hκ i)).le
    _ = _ := by rw [h.euler hκ,sq]

/-- The lower bound (5.3) in the concave case follows by differentiating
the supporting chord to the point (1,…,1). -/
theorem Assumption31i.trace_ge (h : Assumption31i F)
    (hf : ConcaveOn ℝ (gammaPlus n) F) (hκ : κ ∈ gammaPlus n) :
    (n:ℝ) ≤ ∑ i, partialCurvature F κ i := by
  let e : Fin n → ℝ := fun _ ↦ 1
  let L : ℝ → Fin n → ℝ := fun t ↦ t • (e-κ) + κ
  have hL : HasDerivAt L (e-κ) 0 := by
    simpa [L] using ((hasDerivAt_id' (0:ℝ)).smul_const (e-κ)).add_const κ
  have h0 : L 0 = κ := by simp [L]
  have hd := ((h.smooth κ hκ).differentiableAt (by simp)).hasFDerivAt
  have hh := hd.comp_hasDerivAt_of_eq _ hL h0.symm
  have he : (n:ℝ) - F κ ≤ fderiv ℝ F κ (e-κ) := by
    apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.mp hh).mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t ht ht'
    have h₁ : 0 < t := ht
    have h₂ : t < 1 := ht'
    have hv := hf.2 hκ (show e ∈ gammaPlus n from fun _ ↦ one_pos)
      (sub_nonneg.mpr h₂.le) h₁.le (sub_add_cancel 1 t)
    rw [show (1-t) • κ + t • e = L t by
      rw [← AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module'],
      show F e = n from h.normalized] at hv
    simp only [Function.comp_apply,zero_add,h0,smul_eq_mul,le_inv_mul_iff₀ h₁]
    simp only [smul_eq_mul] at hv
    linarith
  rw [map_sub,derivative_partial_sum,derivative_partial_sum,h.euler hκ] at he
  simpa only [e,mul_one,sub_le_sub_iff_right] using he

end ParabolicCurvature
