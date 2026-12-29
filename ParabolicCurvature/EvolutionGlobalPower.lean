import ParabolicCurvature.EvolutionGlobal

/-! # The uniform estimates of Sections 5.2 and 5.3 -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

open Curvature

variable {n : ℕ} {M U V : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (Fin n → ℝ) → ℝ}

namespace Slab

variable [CompactSpace M] (S : Slab M U V F) {A C a H L R ε q δ τ : ℝ} {φ : V → ℝ}

structure PowerData (S : Slab M U V F) (q : ℝ) (φ : V → ℝ) (a C : ℝ) : Prop where
  outer : ∀ x, (S.speed x).Φ = id
  power : ∀ x, Power (S.datum x) q φ
  pos : ∀ x, a ≤ S.g x
  value : ∀ x, S.g x ≤ C
  linear : ∀ x i, |(S.datum x).linearPart i| ≤ C
  constPart : ∀ x i, (S.datum x).constantPart i ≤ C

structure FlatPower (S : Slab M U V F) (q : ℝ) (φ : V → ℝ) (a C : ℝ) : Prop
    extends S.PowerData q φ a C where
  flat : ∀ x, (S.chart x).K = 0
  riemannian : ∀ x, (S.chart x).σ = 1
  support : ∀ x, (S.radial x).s (S.chart x).z ≤ C
  expanding : ∀ x, F (S.κ x) ≤ S.g x

def flatLimit (n : ℕ) (A a C q : ℝ) := max A ((2*n*C)/((q-1)*a/C))

theorem power_lower (h₁ : Assumption31i F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (ha : 0 < a) (hq : 2 < q) (h : S.FlatPower q φ a C)
    (h₀ : ∀ x ∈ S.initial, S.B x ≤ A) :
    ∀ x i, (flatLimit n A a C q)⁻¹ ≤ S.κ x i := by
  apply S.lower_of_trace
  apply S.trace_bound h₀
  intro x hx hm
  exact power_flat_lower (S.motion x hx) (h.power x) (S.inverse x) (S.convex x)
    (h.flat x) (h.riemannian x) (h.outer x) (S.spectral x) h₁ hi hq ha
    (h.pos x) (h.support x) (h.constPart x) (h.value x) hm

omit [CompactSpace M] in
theorem estimate_3_7 (h₁ : Assumption31i F) (h₂ : Assumption31ii F)
    (hA : 0 < A) (ha : 0 < a) (hC : 0 < C) (hq : 2 < q) :
    ∃ B : ℝ, 0 < B ∧ ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (T : Slab W D V F),
      T.FlatPower q φ a C → (∀ x ∈ T.initial, T.B x ≤ A) →
      ∀ x i, (flatLimit n A a C q)⁻¹ ≤ T.κ x i ∧ T.κ x i ≤ B := by
  have hp : 0 < flatLimit n A a C q := lt_max_of_lt_left hA
  obtain ⟨B,hB,hb⟩ := h₂.upper_curvature h₁ (inv_pos.mpr hp) hC
  refine ⟨B,hB,?_⟩
  intro W E _ _ _ _ T h h₀ x i
  have hl := T.power_lower h₁ h₂.inverse_concave ha hq h h₀ x
  exact ⟨hl i,hb _ hl ((h.expanding x).trans (h.value x)) i⟩

theorem estimate_3_13_ii (h₁ : Assumption31i F)
    (hc : ConcaveOn ℝ (gammaPlus n) F) (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (ha : 0 < a) (hq : 2 < q) (he : 0 < ε) (h : S.FlatPower q φ a C)
    (hr : ∀ x i, ε ≤ (q-1)/q + Power.ratio (S.chart x) q φ i)
    (h₀ : ∀ x ∈ S.initial, S.B x ≤ A)
    (h₀' : ∀ x ∈ S.initial, ∀ i, S.κ x i ≤ A) :
    ∀ x i, (flatLimit n A a C q)⁻¹ ≤ S.κ x i ∧ S.κ x i ≤ max A (C / (q*ε*a)) := by
  have hu : ∀ x i, S.κ x i ≤ max A (C / (q*ε*a)) := by
    apply S.top_bound h₀'
    intro x hx i htop hm
    exact top_flat_spectral (S.motion x hx) (h.power x) hq (h.outer x) (h.flat x)
      (h.riemannian x) (S.spectral x) h₁ hc (S.convex x) htop
      ((S.value x).trans_le (h.expanding x)) (abs_le.mp (h.linear x i)).1 ha
      (h.pos x) he (hr x i) hm
  exact fun x i => ⟨S.power_lower h₁ hi ha hq h h₀ x i,hu x i⟩

omit [CompactSpace M] in
theorem estimate_3_13_i (h₁ : Assumption31i F)
    (hc : ConcaveOn ℝ (gammaPlus n) F) (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (hΛ : Lambda F) (hA : 0 < A) (ha : 0 < a) (hC : 0 < C) (hq : 2 < q) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (T : Slab W D V F), T.FlatPower q φ a C →
      (∀ x i, ε ≤ 1 + Power.ratio (T.chart x) q φ i) →
      (∀ x ∈ T.initial, T.B x ≤ A) →
      (∀ x ∈ T.initial, ∀ i, T.κ x i ≤ A) →
      ∀ x i, (flatLimit n A a C q)⁻¹ ≤ T.κ x i ∧ T.κ x i ≤ B := by
  have hp : 0 < flatLimit n A a C q := lt_max_of_lt_left hA
  obtain ⟨L,hL,hb⟩ := lambda_bound h₁ hΛ (inv_pos.mpr hp) hC
  let D := max C L
  refine ⟨max A ((n*D+D)/(q*ε*a)),lt_max_of_lt_left hA,?_⟩
  intro W E _ _ _ _ T h hr h₀ h₀'
  have hl := T.power_lower h₁ hi ha hq h h₀
  have hu : ∀ x i, T.κ x i ≤ max A ((n*D+D)/(q*ε*a)) := by
    apply T.top_bound h₀'
    intro x hx i _ hm
    have H := T.frame x
    have hs (j) : (T.speed x).w j * (T.chart x).κ j ^ 2 ≤ D := by
      rw [(T.speed x).spectral_weight H (T.spectral x) h₁ (T.convex x)]
      exact le_max_of_le_right (hb _ ⟨T.convex x,hl x⟩
        ((h.expanding x).trans (h.value x)) j)
    exact top_flat_lambda (T.motion x hx) (h.power x) hq (h.outer x) (h.flat x)
      (h.riemannian x)
      (fun j => ((T.speed x).weight_pos H (T.spectral x) h₁ (T.convex x) j).le)
      (second_nonpos H (T.spectral x) h₁ hc (T.convex x) i) (T.convex x i) hs
      ((neg_le_neg (le_max_left C L)).trans (abs_le.mp (h.linear x i)).1)
      ha (h.pos x) he (hr x i) hm
  exact fun x i => ⟨hl x i,hu x i⟩

def deSitterTop (n : ℕ) (A C a q ε : ℝ) :=
  max A ((C+2*n) / (-q*ε*a))

def deSitterLimit (n : ℕ) (A C a δ H R : ℝ) :=
  let D := max (max C (C^2)) (n * R * R)
  max A (weightedConstant n a D (2*D) δ) / δ * H

omit [CompactSpace M] in
theorem square_bound (h₁ : Assumption31i F) (hR : 0 < R)
    (hu : ∀ x i, S.κ x i ≤ R) (x : M) : (S.speed x).square ≤ n * R * R := by
  have hh := h₁.strictMonoOn.monotoneOn (S.convex x)
    (show (fun _ => R) ∈ gammaPlus n from fun _ => hR) (hu x)
  rw [value_const h₁ hR,mul_comm,
    ← (S.speed x).spectral_value (S.frame x) (S.spectral x) (S.convex x)] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hR.le)
  rw [square,← (S.speed x).trace_eq (S.frame x),Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu x i)
    (mul_nonneg ((S.speed x).weight_pos (S.frame x) (S.spectral x) h₁ (S.convex x) i).le
      (S.convex x i).le)

theorem estimate_3_16 (h₁ : Assumption31i F)
    (hc : ConcaveOn ℝ (gammaPlus n) F) (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (hK : ∀ x, (S.chart x).K = 1) (hσ : ∀ x, (S.chart x).σ = -1)
    (hA : 0 < A) (ha : 0 < a) (hC : 0 ≤ C) (hq : q < 0) (he : 0 < ε) (hd : 0 < δ)
    (h : S.PowerData q φ a C) (hθ : S.RadialData C δ H) (hF : ∀ x, S.g x ≤ F (S.κ x))
    (hr : ∀ x i, Power.ratio (S.chart x) q φ i ≤ 1 - ε)
    (h₀ : ∀ x ∈ S.initial, S.B x ≤ A)
    (h₀' : ∀ x ∈ S.initial, ∀ i, S.κ x i ≤ A) :
    ∀ x i, (deSitterLimit n A C a δ H (deSitterTop n A C a q ε))⁻¹ ≤ S.κ x i ∧
      S.κ x i ≤ deSitterTop n A C a q ε := by
  let R := deSitterTop n A C a q ε
  have hR : 0 < R := lt_max_of_lt_left hA
  have hu : ∀ x i, S.κ x i ≤ R := by
    apply S.top_bound h₀'
    intro x hx i htop hm
    exact top_deSitter_spectral (S.motion x hx) (h.power x) hq (h.outer x) (hK x) (hσ x)
      (S.spectral x) h₁ hc (S.convex x) htop (abs_le.mp (h.linear x i)).1 ha
      (h.pos x) he (hr x i) hm
  let D := max (max C (C^2)) (n * R * R)
  have he' : C ≤ D := le_max_of_le_left (le_max_left _ _)
  have hl : ∀ x i, (deSitterLimit n A C a δ H R)⁻¹ ≤ S.κ x i := by
    apply S.lower_of_trace
    apply S.weighted_trace_bound (by exact_mod_cast h₁.dimension_pos) hd hθ.lower hθ.upper hA.le h₀
    intro x hx hm
    have Hx := S.frame x
    have hV : |S.g x * (S.chart x).B ((S.chart x).N (S.chart x).z) (S.radial x).pole| ≤ D := by
      rw [abs_mul]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      rw [sq]
      exact mul_le_mul ((abs_of_pos (ha.trans_le (h.pos x))).trans_le (h.value x))
        (hθ.normal x) (abs_nonneg _) hC
    exact deSitter_lower (S.motion x hx) (S.inverse x) (S.convex x)
      (by exact_mod_cast h₁.dimension_pos) ha (hC.trans he') (hK x) (hσ x) (h.outer x)
      ((S.value x).symm ▸ h₁.positive _ (S.convex x))
      (fun i => ((S.speed x).weight_pos Hx (S.spectral x) h₁ (S.convex x) i).le)
      (inverse_quadratic Hx (S.spectral x) h₁ hi (S.convex x))
      ((hF x).trans_eq (S.value x).symm) (h.pos x)
      (le_max_of_le_right (S.square_bound h₁ hR hu x)) (h.power x).xx_zero
      (fun i => (abs_le.mp (h.linear x i)).2.trans he')
      (fun i => (h.constPart x i).trans he') hV ((hθ.drift x).trans he') hd (hθ.lower x) hm
  exact fun x i => ⟨hl x i,hu x i⟩

end Slab
end ParabolicCurvature.Evolution
