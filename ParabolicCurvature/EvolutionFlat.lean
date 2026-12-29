import ParabolicCurvature.EvolutionWeighted

/-! # The estimates for B when K ≤ 0 -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

open Curvature

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem square_nonneg (hw : ∀ i, 0 ≤ f.w i) : 0 ≤ f.square :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem tr_nonneg (hw : ∀ i, 0 ≤ f.w i) : 0 ≤ f.tr :=
  Finset.sum_nonneg fun i _ => hw i

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem inverse_speed (h : f.Φ = fun x => -x⁻¹) (hp : 0 < f.value c.z) (d : Datum r) :
    f.prime * f.value c.z + velocity d f c.z = d.value c.z + 2 * (f.value c.z)⁻¹ ∧
    velocity d f c.z - f.prime * f.value c.z = d.value c.z := by
  obtain ⟨he,hp',_⟩ := outer_inverse h hp
  have hh : f.prime * f.value c.z = (f.value c.z)⁻¹ := by
    rw [hp',sq,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
  rw [hh,velocity,he]
  constructor <;> ring

theorem inverse_good (h : f.Φ = fun x => -x⁻¹) (hp : 0 < f.value c.z)
    (hi : InverseQuadratic f) : ∀ i, 0 ≤ goodTerm f i := by
  obtain ⟨_,h₁,h₂⟩ := outer_inverse h hp
  exact good_nonneg hi (h₁.symm ▸ sq_nonneg _) (by rw [h₁,h₂]; linarith)

theorem linear_good (h : f.Φ = id) (hp : 0 < f.value c.z)
    (hi : InverseQuadratic f) : ∀ i, 0 ≤ goodTerm f i := by
  obtain ⟨_,h₁,h₂⟩ := outer_identity h
  exact good_nonneg hi (by rw [h₁]; norm_num) (by rw [h₁,h₂]; positivity)

variable {a C : ℝ}

/-- Lemma 5.2 in Euclidean and hyperbolic space, at a maximum of B. -/
theorem lemma_5_2_nonpos (h : c.Motion (velocity d f)) (hb : Inverse c b)
    (hk : ∀ i, 0 < c.κ i) (hn : 0 < n) (ha : 0 < a) (hC : 0 ≤ C)
    (hK : c.K ≤ 0) (hσ : c.σ = 1) (hΦ : f.Φ = fun x => -x⁻¹)
    (hp : 0 < f.value c.z) (hw : ∀ i, 0 ≤ f.w i) (hi : InverseQuadratic f)
    (hF : (f.value c.z)⁻¹ ≤ traceB b c.z)
    (hxx : ∀ i, c.K * d.value c.z + d.xx i ≤ -a)
    (hl : ∀ i, d.linearPart i ≤ C) (hc : ∀ i, d.constantPart i ≤ C)
    (hd : d.value c.z ≤ C) (hm : PastMax c (traceB b)) :
    traceB b c.z ≤ max 1 (((n:ℝ) * (2*C+2) + C) * n / a) := by
  have hB := trace_pos hb h.toFrame hk hn
  have pp : 0 ≤ f.prime := by rw [(outer_inverse hΦ hp).2.1]; exact sq_nonneg _
  have hx := inverse_speed hΦ hp d
  have ht := (drift_maximum d hb.trace_reg pp hw hm).trans
    (trace_inequality h hb hk hn ha.le (inverse_good hΦ hp hi) (by rw [hx.2]; exact hxx) hl hc)
  rw [hx.1,hσ] at ht
  have he : (-1 * f.prime * f.square + c.K * f.prime * f.tr) * traceB b c.z ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (add_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (square_nonneg hw))
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hK pp) (tr_nonneg hw))) hB.le
  apply quadratic_bound (L:=(n:ℝ)*2 + C) (N:=(n:ℝ)*(2*C)) hB ha hn
  · have hh : d.value c.z + 2 * (f.value c.z)⁻¹ ≤ C + 2 * traceB b c.z := by linarith
    linarith only [ht,he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) n)]
  intro hB'
  linarith only [mul_le_mul_of_nonneg_left hB'
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hC)]

/-- The Euclidean linear-speed bound used for Theorems 3.7 and 3.13.
The coefficient of B is f_s and is uniformly negative. -/
theorem linear_flat_bound (h : c.Motion (velocity d f)) (hb : Inverse c b)
    (hk : ∀ i, 0 < c.κ i) (hn : 0 < n) (ha : 0 < a)
    (hK : c.K = 0) (hσ : c.σ = 1) (hΦ : f.Φ = id)
    (hp : 0 < f.value c.z) (hw : ∀ i, 0 ≤ f.w i) (hi : InverseQuadratic f)
    (hxx : ∀ i, d.xx i = 0)
    (hl : ∀ i, d.linearPart i ≤ -a) (hc : ∀ i, d.constantPart i ≤ C)
    (hd : d.value c.z ≤ C) (hm : PastMax c (traceB b)) :
    traceB b c.z ≤ (2*n*C) / a := by
  have hB := trace_pos hb h.toFrame hk hn
  obtain ⟨h₁,h₂,_⟩ := outer_identity hΦ
  have pp : 0 ≤ f.prime := by rw [h₂]; norm_num
  have ht := (drift_maximum d hb.trace_reg pp hw hm).trans (trace_inequality h hb hk hn
    (le_refl 0) (linear_good hΦ hp hi) (by intro i; simp [hK,hxx]) hl hc)
  rw [velocity,h₁,h₂,hσ,hK] at ht
  rw [le_div_iff₀ ha]
  linarith only [ht,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n),
    mul_nonneg (square_nonneg hw) hB.le]

end ParabolicCurvature.Evolution
