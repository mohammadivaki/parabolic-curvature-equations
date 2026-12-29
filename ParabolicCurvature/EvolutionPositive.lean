import ParabolicCurvature.EvolutionFlat

/-! # The estimates for B when K = 1 -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

open Curvature
variable {a C M δ τ : ℝ}

def weightedConstant (n : ℕ) (a C M δ : ℝ) :=
  max 1 (((2*C + M/δ) + n * (2*C + 2)) * n / a)

theorem weighted_bound (h : c.Motion (velocity d f)) (hb : Inverse c b)
    (hk : ∀ i, 0 < c.κ i) (hn : 0 < n) (ha : 0 < a)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hK : c.K = 1)
    (hp : 0 ≤ f.prime) (hw : ∀ i, 0 ≤ f.w i)
    (hgood : ∀ i, 0 ≤ goodTerm f i)
    (hxx : ∀ i, velocity d f c.z - f.prime * f.value c.z + d.xx i ≤ -a)
    (hl : ∀ i, d.linearPart i ≤ C) (hc : ∀ i, d.constantPart i ≤ C)
    (hS : -c.σ * f.prime * f.square ≤ C)
    (hF : c.σ * (f.prime * f.value c.z + velocity d f c.z) ≤ C + 2 * traceB b c.z)
    (hR : -δ * f.prime * f.tr -
      (velocity d f c.z + f.prime * f.value c.z) * c.B (c.N c.z) r.pole - driftTheta d ≤ M)
    (hδ : 0 < δ) (hd : 2*δ ≤ r.theta c.z)
    (hm : PastMax c (fun y => logTest δ (traceB b y) (r.theta y))) :
    traceB b c.z ≤ weightedConstant n a C M δ := by
  have hh : δ < r.theta c.z := by linarith
  have hB := trace_pos hb h.toFrame hk hn
  have he := weighted_trace h hb hk hn ha.le hp hw hgood (by simpa only [hK,one_mul]) hl hc hh hm
  rw [hK,neg_one_mul,one_mul] at he
  have hd' : δ ≤ r.theta c.z - δ := by linarith
  have h₁ := add_le_add (add_le_add_left hS C) (div_le_div₀ hM hR hδ hd')
  have h₂ := mul_le_mul_of_nonneg_right h₁ hB.le
  have h₃ := mul_le_mul_of_nonneg_left (add_le_add_left hF C) (Nat.cast_nonneg (α:=ℝ) n)
  apply quadratic_bound (L:=2*C + M/δ + 2*n) (N:=(n:ℝ)*(2*C)) hB ha hn
  · linarith only [he,h₂,h₃]
  intro hb'
  linarith only [mul_le_mul_of_nonneg_left hb'
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hC)]

/-- Absorption of the 1/F term by the negative multiple of 1/F²
at the maximum of the weighted trace. -/
theorem absorb_inverse {z p g x S : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (ht : 0 < τ)
    (hs : τ ≤ S) (hx : 0 ≤ x) (hp : |p| ≤ C) (hz : |z| ≤ C) (hg : |g| ≤ C) :
    -δ * x^2 * S - (p + 2*x)*z - g ≤ C^2 / (δ*τ) + C^2 + C := by
  have he : -δ * x^2 * τ + 2*x*C ≤ C^2 / (δ*τ) := by
    rw [le_div_iff₀ (mul_pos hδ ht)]
    linarith only [sq_nonneg (δ*τ*x-C)]
  have hh : |p*z| ≤ C^2 := by rw [abs_mul,sq]; exact mul_le_mul hp hz (abs_nonneg _) hC
  linarith only [he,(abs_le.mp hh).1,(abs_le.mp hg).1,
    mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hx,
    mul_le_mul_of_nonneg_left hs (mul_nonneg hδ.le (sq_nonneg x))]

/-- Lemma 5.2 in the sphere and de Sitter space, at a maximum of
B / (ϑ′ − δ). The two alternatives bound the signed curvature square. -/
theorem lemma_5_2_positive (h : c.Motion (velocity d f)) (hb : Inverse c b)
    (hk : ∀ i, 0 < c.κ i) (hn : 0 < n) (ha : 0 < a)
    (hC : 1 ≤ C) (hK : c.K = 1)
    (hS : c.σ = 1 ∨ c.σ = -1 ∧ f.square ≤ f.value c.z ^ 2)
    (hΦ : f.Φ = fun x => -x⁻¹) (hp : 0 < f.value c.z)
    (hw : ∀ i, 0 ≤ f.w i) (hi : InverseQuadratic f)
    (ht : 0 < τ) (htr : τ ≤ f.tr) (hF : (f.value c.z)⁻¹ ≤ traceB b c.z)
    (hxx : ∀ i, d.value c.z + d.xx i ≤ -a)
    (hl : ∀ i, d.linearPart i ≤ C) (hc : ∀ i, d.constantPart i ≤ C)
    (hφ : |d.value c.z| ≤ C)
    (hz : |c.B (c.N c.z) r.pole| ≤ C) (hg : |driftTheta d| ≤ C)
    (hδ : 0 < δ) (hd : 2*δ ≤ r.theta c.z)
    (hm : PastMax c (fun y => logTest δ (traceB b y) (r.theta y))) :
    traceB b c.z ≤ weightedConstant n a C (C^2 / (δ*τ) + C^2 + C) δ := by
  have hh := inverse_speed hΦ hp d
  have hv := (outer_inverse hΦ hp).2.1
  have pp : 0 ≤ f.prime := hv.symm ▸ sq_nonneg _
  have hx := (inv_pos.mpr hp).le
  have hC' := zero_le_one.trans hC
  apply weighted_bound h hb hk hn ha hC' (by positivity) hK pp hw (inverse_good hΦ hp hi)
    (by rw [hh.2]; exact hxx) hl hc _ _ _ hδ hd hm
  · rcases hS with hs | ⟨hs,he⟩
    · rw [hs,neg_one_mul]
      exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pp) (square_nonneg hw)).trans hC'
    rw [hs,neg_neg,one_mul,hv]
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
    rw [← mul_pow,inv_mul_cancel₀ hp.ne',one_pow]
    exact hC
  · rw [hh.1]
    rcases hS with hs | ⟨hs,_⟩
    · rw [hs,one_mul]; linarith [(abs_le.mp hφ).2]
    · rw [hs,neg_one_mul]; linarith [(abs_le.mp hφ).1]
  · rw [add_comm (velocity d f c.z),hh.1,hv]
    exact absorb_inverse hC' hδ ht htr hx hφ hz hg

/-- The lower curvature estimate at the end of Section 5.3. -/
theorem deSitter_lower (h : c.Motion (velocity d f)) (hb : Inverse c b)
    (hk : ∀ i, 0 < c.κ i) (hn : 0 < n) (ha : 0 < a)
    (hC : 0 ≤ C) (hK : c.K = 1) (hσ : c.σ = -1) (hΦ : f.Φ = id)
    (hp : 0 < f.value c.z) (hw : ∀ i, 0 ≤ f.w i) (hi : InverseQuadratic f)
    (hF : d.value c.z ≤ f.value c.z) (hφ : a ≤ d.value c.z) (hS : f.square ≤ C)
    (hxx : ∀ i, d.xx i = 0)
    (hl : ∀ i, d.linearPart i ≤ C) (hc : ∀ i, d.constantPart i ≤ C)
    (hz : |d.value c.z * c.B (c.N c.z) r.pole| ≤ C) (hg : |driftTheta d| ≤ C)
    (hδ : 0 < δ) (hd : 2*δ ≤ r.theta c.z)
    (hm : PastMax c (fun y => logTest δ (traceB b y) (r.theta y))) :
    traceB b c.z ≤ weightedConstant n a C (2*C) δ := by
  obtain ⟨hv,pp,_⟩ := outer_identity hΦ
  have hB := trace_pos hb h.toFrame hk hn
  apply weighted_bound h hb hk hn ha hC (by positivity) hK (by rw [pp]; norm_num)
    hw (linear_good hΦ hp hi) _ hl hc _ _ _ hδ hd hm
  · intro i
    rw [velocity,hv,pp,hxx]
    linarith
  · simpa only [hσ,neg_neg,pp,one_mul] using hS
  · rw [velocity,hv,hσ,pp]
    linarith
  · rw [velocity,hv,pp,one_mul,sub_add_cancel]
    linarith only [(abs_le.mp hz).1,(abs_le.mp hg).1,mul_nonneg hδ.le (tr_nonneg hw)]

end ParabolicCurvature.Evolution
