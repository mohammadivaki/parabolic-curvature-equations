import ParabolicCurvature.EvolutionShape
import ParabolicCurvature.EvolutionInverse

/-! # Evolution of the inverse shape operator -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {b : MatrixField U n}

/-- The extra quadratic term in Lemma 4.3, after the Codazzi identity. -/
def inverseTerm (f : Curvature c) (i j : Fin n) :=
  ∑ k, f.w k * ∑ l, (c.κ l)⁻¹ * D (c.e i) (c.A k l) c.z * D (c.e j) (c.A k l) c.z

theorem inverse_term (f : Curvature c) (h : c.Frame) (hb : Inverse c b) (i j : Fin n) :
    ∑ k, f.w k * D (c.e k) (D (c.e k) (b i j)) c.z =
      (c.κ i)⁻¹ * (c.κ j)⁻¹ * (-(∑ k, f.w k * D (c.e k) (D (c.e k) (c.A i j)) c.z)
        + 2 * inverseTerm f i j) := by
  rw [inverseTerm,Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have he (l) : D (c.e k) (c.A i l) c.z = D (c.e i) (c.A k l) c.z := by
    rw [h.symmetric_first i l k,h.codazzi l i k,h.symmetric_first l k i]
  have he' (l) : D (c.e k) (c.A l j) c.z = D (c.e j) (c.A k l) c.z := by
    rw [h.codazzi l j k,h.symmetric_first l k j]
  rw [hb.second h]
  have hh : ∑ l, (c.κ l)⁻¹ * D (c.e k) (c.A i l) c.z * D (c.e k) (c.A l j) c.z =
      ∑ l, (c.κ l)⁻¹ * D (c.e i) (c.A k l) c.z * D (c.e j) (c.A k l) c.z :=
    Finset.sum_congr rfl fun l _ => by rw [he l,he' l]
  rw [hh]
  ring

/-- Lemma 4.3 in an orthonormal principal frame, including off-diagonal entries. -/
theorem lemma_4_3 (f : Curvature c) (h : c.Frame) (hb : Inverse c b) (i j : Fin n) :
    f.tensorL b (fun l => (c.κ l)⁻¹) i j =
      -((c.κ i)⁻¹ * (c.κ j)⁻¹) * f.tensorL c.A c.κ i j -
      2 * f.prime * (c.κ i)⁻¹ * (c.κ j)⁻¹ * inverseTerm f i j := by
  rw [f.tensorL_eq h,f.tensorL_eq h,Curvature.L,Curvature.L,hb.first h,inverse_term f h hb]
  ring

end ParabolicCurvature.Evolution
