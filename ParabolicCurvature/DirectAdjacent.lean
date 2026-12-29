import ParabolicCurvature.DirectRecursion

/-! # Concavity and strict increase of adjacent elementary quotients -/

noncomputable section

open Finset Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n k ℓ p : ℕ} {κ : Fin n → ℝ} {ε c : ℝ}


namespace RatioTheory

variable {s : Finset (Fin n)} {x y : Fin n → ℝ} {a b : ℝ}

theorem harmonic_upper (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    harmonic a b ≤ t^2 * a + (1-t)^2 * b := by
  rw [harmonic,div_le_iff₀ (add_pos ha hb)]
  nlinarith only [sq_nonneg (t*a - (1-t)*b)]

theorem harmonic_equal (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ harmonic a b = t^2 * a + (1-t)^2 * b := by
  refine ⟨b/(a+b),by positivity,?_⟩
  rw [harmonic]
  field_simp
  ring

theorem harmonic_monotone {u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : a ≤ u) (hv : b ≤ v) :
    harmonic a b ≤ harmonic u v ∧ (a < u → harmonic a b < harmonic u v) := by
  obtain ⟨t,ht,he⟩ := harmonic_equal (ha.trans_le hu) (hb.trans_le hv)
  rw [he]
  have hw := mul_le_mul_of_nonneg_left hv (sq_nonneg (1-t))
  exact ⟨(harmonic_upper ha hb t).trans
    (add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg t)) hw),
    fun h ↦ (harmonic_upper ha hb t).trans_lt
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (sq_pos_of_pos ht)) hw)⟩

theorem ratio_monotone (hp : p < s.card) (hx : x ∈ gammaPlus n) (hy : y ∈ gammaPlus n)
    (hle : x ≤ y) :
    ratio s p x ≤ ratio s p y ∧
      ((∃ i ∈ s, x i < y i) → ratio s p x < ratio s p y) := by
  induction p generalizing s with
  | zero =>
    rw [ratio_zero,ratio_zero]
    exact ⟨sum_le_sum (fun i _ ↦ hle i),sum_lt_sum (fun i _ ↦ hle i)⟩
  | succ p ih =>
    have h (i : Fin n) (hi : i ∈ s) :=
      show harmonic (x i) (ratio (s.erase i) p x) ≤ harmonic (y i) (ratio (s.erase i) p y) ∧
        (x i < y i → harmonic (x i) (ratio (s.erase i) p x) <
          harmonic (y i) (ratio (s.erase i) p y)) from by
          have hd : p < (s.erase i).card := by rw [card_erase_of_mem hi]; omega
          exact harmonic_monotone (hx i) (ratio_pos hd hx) (hle i) (ih hd).1
    have hc : 0 < (p:ℝ)+2 := by positivity
    rw [← mul_le_mul_iff_right₀ hc,← mul_lt_mul_iff_right₀ hc,ratio_step hp hx,ratio_step hp hy]
    refine ⟨sum_le_sum fun i hi ↦ (h i hi).1,?_⟩
    rintro ⟨i,hi,ht⟩
    exact sum_lt_sum (fun j hj ↦ (h j hj).1) ⟨i,hi,(h i hi).2 ht⟩

theorem ratio_concave (hp : p < s.card) : ConcaveOn ℝ (gammaPlus n) (ratio s p) := by
  induction p generalizing s with
  | zero =>
    refine ⟨gammaPlus_convex n,fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp [ratio_zero,Finset.mul_sum,Finset.sum_add_distrib]
  | succ p ih =>
    refine ⟨gammaPlus_convex n,?_⟩
    intro x hx y hy a b ha hb hab
    have hz := gammaPlus_convex n hx hy ha hb hab
    have hc : 0 < (p:ℝ)+2 := by positivity
    rw [smul_eq_mul,smul_eq_mul,← mul_le_mul_iff_right₀ hc,mul_add,
      mul_left_comm _ a,mul_left_comm _ b,ratio_step hp hx,ratio_step hp hy,
      ratio_step hp hz,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hd : p < (s.erase i).card := by rw [card_erase_of_mem hi]; omega
    obtain ⟨t,_,he⟩ := harmonic_equal (hz i) (ratio_pos hd hz)
    have h := (ih hd).2 hx hy ha hb hab
    simp only [smul_eq_mul] at h
    rw [he,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    have h₁ := mul_le_mul_of_nonneg_left (harmonic_upper (hx i) (ratio_pos hd hx) t) ha
    have h₂ := mul_le_mul_of_nonneg_left (harmonic_upper (hy i) (ratio_pos hd hy) t) hb
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h (sq_nonneg (1-t))]

end RatioTheory

end ParabolicCurvature
