import ParabolicCurvature.SpectralComplex
import ParabolicCurvature.SpectralExtension

/-! # The complex roots close to a real spectrum -/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace ParabolicCurvature.Invariants

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


open Finset MvPolynomial

variable {n : ℕ} {x y : Fin n → ℂ} {B : ℝ}

theorem product (x : Fin n → ℂ) (t : ℂ) :
    (∏ i, (x i - t)) =
      ∑ p ∈ Finset.range (n+1), eval x (esymm (Fin n) ℂ p) * (-t)^(n-p) := by
  simp only [sub_eq_add_neg]
  rw [Finset.prod_add x (fun _ ↦ -t),Finset.sum_powerset,card_univ,Fintype.card_fin]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [esymm,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_const,card_sdiff_of_subset (mem_powersetCard.mp hs).1,
    (mem_powersetCard.mp hs).2,card_univ,Fintype.card_fin]
  simp

theorem product_bound (x y : Fin n → ℂ) (i : Fin n) (hb : 1 ≤ B) (hy : ‖y i‖ ≤ B) :
    ‖∏ j, (x j - y i)‖ ≤ (n+1:ℝ) * (dist (elem x) (elem y) * B^(n-1)) := by
  have he : (∏ j, (y j - y i)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hn := dist_nonneg (x:=elem x) (y:=elem y)
  rw [← sub_zero (∏ j, (x j - y i)),← he,product,product,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (dist (elem x) (elem y) * B^(n-1)) ?_).trans_eq
    (by simp [nsmul_eq_mul])
  intro p hp
  rw [← sub_mul,norm_mul,norm_pow,norm_neg]
  have hp' : p ≤ n := Nat.le_of_lt_succ (mem_range.mp hp)
  cases p with
  | zero =>
    simp [esymm]
    positivity
  | succ p =>
    refine mul_le_mul ?_ ((pow_le_pow_left₀ (norm_nonneg _) hy _).trans
      (pow_le_pow_right₀ hb (by omega))) (by positivity) hn
    rw [dist_eq_norm]
    exact norm_le_pi_norm (elem x - elem y) ⟨p,hp'⟩

theorem roots_bound (hb : 0 ≤ B) (hy : ‖elem y‖ ≤ B) :
    ‖y‖ ≤ 1 + (n+1:ℝ) * B := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  by_cases hi : 1 ≤ ‖y i‖
  · have hh := product_bound 0 y i hi le_rfl
    have hz : elem (0 : Fin n → ℂ) = 0 := by
      ext j : 1
      simp only [elem,esymm,map_sum,map_prod,eval_X]
      exact Finset.sum_eq_zero fun s hs ↦ by
        obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < #s by
          rw [(mem_powersetCard.mp hs).2]; omega)
        exact Finset.prod_eq_zero hk rfl
    simp only [Pi.zero_apply,zero_sub,Finset.prod_const,card_univ,Fintype.card_fin,
      norm_pow,norm_neg,hz,dist_zero_left] at hh
    have hj : ‖y i‖^n = ‖y i‖ * ‖y i‖^(n-1) := by
      rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ n from Nat.zero_lt_of_lt i.isLt)]
    rw [hj,← mul_assoc] at hh
    have ha := le_of_mul_le_mul_right hh (pow_pos (zero_lt_one.trans_le hi) _)
    exact ha.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans (by linarith))
  exact (le_of_not_ge hi).trans (le_add_of_nonneg_right (by positivity))

theorem embed_smooth (n : ℕ) : ContDiff ℝ ∞ (embed (n:=n)) :=
  contDiff_pi.mpr fun i ↦ Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ _ i)

theorem elem_smooth (n : ℕ) : ContDiff ℂ ∞ (elem (n:=n)) :=
  contDiff_pi.mpr fun _ ↦ poly_smooth _

theorem neighborhoods (K : Set (Fin n → ℝ)) (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ (i : ℕ) (x : Fin n → ℝ), x ∈ K →
      ∀ y : Fin n → ℂ, dist (elem y) (elem (embed x)) < 4*radius n i →
        ‖y‖ ≤ R ∧ ∀ j, |(y j).im| * ((i:ℝ)+1) ≤ R := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    ((elem_smooth n).continuous.comp (embed_smooth n).continuous).continuousOn
  let A := 1 + (n+1:ℝ) * (|C| + 4)
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have ha := zero_lt_one.trans_le hA
  let D := (n+1:ℝ) * 4 * A^(n-1)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨A+D,by positivity,fun i x hx y hy ↦ ?_⟩
  rw [dist_comm] at hy
  have ht : ‖elem y‖ ≤ |C| + 4 := by
    refine (norm_le_norm_add_norm_sub (elem (embed x)) (elem y)).trans
      (add_le_add ((hC x hx).trans (le_abs_self C)) ?_)
    rw [← dist_eq_norm]
    have hr : radius n i ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by simp))
    exact hy.le.trans (by linarith)
  have hB : ‖y‖ ≤ A := roots_bound (by positivity) ht
  refine ⟨hB.trans (le_add_of_nonneg_right hd),fun j ↦ ?_⟩
  have h₀ : n ≠ 0 := (Nat.zero_lt_of_lt j.isLt).ne'
  have hu : |(y j).im|^n ≤ ‖∏ r, (embed x r - y j)‖ := by
    rw [norm_prod]
    have hh : (∏ _r : Fin n, |(y j).im|) ≤ ∏ r, ‖embed x r - y j‖ := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      intro r _
      simpa [embed] using Complex.abs_im_le_norm (embed x r - y j)
    simpa using hh
  have hw := hu.trans (product_bound _ y j hA ((norm_le_pi_norm y j).trans hB))
  apply le_of_pow_le_pow_left₀ h₀ (by positivity)
  rw [mul_pow]
  calc
    _ ≤ ((n+1:ℝ) * (4*radius n i * A^(n-1))) * ((i:ℝ)+1)^n := by
      apply mul_le_mul_of_nonneg_right (hw.trans ?_) (by positivity)
      gcongr
    _ = D := by
      unfold D radius
      rw [inv_pow]
      have hp : ((i:ℝ)+1)^n ≠ 0 := by positivity
      field_simp
    _ ≤ A+D := le_add_of_nonneg_left ha.le
    _ ≤ (A+D)^n := le_self_pow₀ (hA.trans (le_add_of_nonneg_right hd)) h₀

end ParabolicCurvature.Invariants
