import ParabolicCurvature.EvolutionEstimate
import ParabolicCurvature.EvolutionLog

/-! # Maximum tests for the sum of the principal radii

The tests are B and log B + α(ϑ′). Equation (5.4) cancels the gradient
squares and gives the sign of the coefficient of the trace of Fᵢⱼ.
-/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

open Curvature

theorem drift_maximum {g : U → ℝ} (d : Datum r)
    (hg : ContDiffAt ℝ ∞ g c.z) (hp : 0 ≤ f.prime) (hw : ∀ i, 0 ≤ f.w i)
    (hm : PastMax c g) : 0 ≤ driftL d f g := by
  obtain ⟨hl,hd⟩ := f.maximum hp hw hg hm
  simpa [driftL,hd] using hl

variable {a C M δ : ℝ}

def driftTheta (d : Datum r) :=
  ∑ l, D (c.e l) r.theta c.z * d.drift l

theorem weighted_trace (h : c.Motion (velocity d f)) (hb : Inverse c b)
    (hk : ∀ i, 0 < c.κ i) (hn : 0 < n) (ha : 0 ≤ a)
    (hp : 0 ≤ f.prime) (hw : ∀ i, 0 ≤ f.w i)
    (hgood : ∀ i, 0 ≤ goodTerm f i)
    (hxx : ∀ i, c.K * (velocity d f c.z - f.prime * f.value c.z) + d.xx i ≤ -a)
    (hl : ∀ i, d.linearPart i ≤ M) (hc : ∀ i, d.constantPart i ≤ C)
    (hd : δ < r.theta c.z)
    (hm : PastMax c (fun y => logTest δ (traceB b y) (r.theta y))) :
    a * ((traceB b c.z)^2 / n) ≤
      (-c.σ * f.prime * f.square + M +
        (-c.K * δ * f.prime * f.tr -
          c.K * (velocity d f c.z + f.prime * f.value c.z) * c.B (c.N c.z) r.pole -
          driftTheta d) / (r.theta c.z - δ)) * traceB b c.z +
      n * (c.σ * (f.prime * f.value c.z + velocity d f c.z) + C) := by
  obtain ⟨hlb,hdb⟩ := f.logarithmic_maximum hp hw hb.trace_reg (r.theta_reg h.toFrame)
    (trace_pos hb h.toFrame hk hn) hd hm
  have he : traceB b c.z / (r.theta c.z - δ) *
      (f.L r.theta + driftTheta d) ≤ driftL d f (traceB b) := by
    rw [driftL,driftTheta,mul_add,Finset.mul_sum]
    simp only [hdb,mul_assoc]
    exact add_le_add_left hlb _
  rw [lemma_4_4 r f h] at he
  have ht := he.trans (trace_inequality h hb hk hn ha hgood hxx hl hc)
  have heq : (-c.K * δ * f.prime * f.tr -
          c.K * (velocity d f c.z + f.prime * f.value c.z) * c.B (c.N c.z) r.pole -
          driftTheta d) / (r.theta c.z - δ) * traceB b c.z =
      c.K * f.prime * f.tr * traceB b c.z - traceB b c.z / (r.theta c.z - δ) *
      (c.K * (velocity d f c.z + f.prime * f.value c.z) * c.B (c.N c.z) r.pole +
        c.K * f.prime * f.tr * r.theta c.z + driftTheta d) := by
    have hα := (equation_5_4 hd).2.1
    rw [alpha_deriv hd] at hα
    simp only [div_eq_mul_inv] at hα ⊢
    linear_combination -c.K * f.prime * f.tr * traceB b c.z * hα
  rw [add_mul _ (_ / _),heq]
  linarith only [ht]

/-- At the maximum a negative quadratic term controls every linear remainder. -/
theorem quadratic_bound {B A L N : ℝ} (hB : 0 < B) (ha : 0 < a) (hn : 0 < n)
    (h : a * (B^2 / n) ≤ L * B + N)
    (h₁ : ∀ _ : 1 ≤ B, L * B + N ≤ A * B) :
    B ≤ max 1 (A * n / a) := by
  rcases le_total B 1 with hm|hm
  · exact le_max_of_le_left hm
  have hh := h.trans (h₁ hm)
  rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))] at hh
  apply le_max_of_le_right
  rw [le_div_iff₀ ha]
  exact (mul_le_mul_iff_left₀ hB).mp (by linarith)

theorem principal_lower {R : ℝ} (h : c.Frame) (hb : Inverse c b)
    (hk : ∀ i, 0 < c.κ i) (hB : traceB b c.z ≤ R) (i : Fin n) : R⁻¹ ≤ c.κ i :=
  (inv_le_comm₀ ((inv_pos.mpr (hk i)).trans_le
    ((trace_component_le hb h hk i).trans hB)) (hk i)).mpr ((trace_component_le hb h hk i).trans hB)

end ParabolicCurvature.Evolution
