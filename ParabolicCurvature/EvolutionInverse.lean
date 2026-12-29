import ParabolicCurvature.EvolutionCommutation

/-! # First and second derivatives of the inverse shape operator -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

open Chart

/-- A smooth local inverse, specified by multiplication. -/
structure Inverse (c : Chart n U V) (b : MatrixField U n) : Prop where
  reg : ∀ i j, ContDiffAt ℝ ∞ (b i j) c.z
  mul : ∀ i j, (fun y => ∑ l, b i l y * c.A l j y) =ᶠ[𝓝 c.z] fun _ => δ i j

namespace Inverse
variable {c : Chart n U V} {b : MatrixField U n} (hb : Inverse c b)
include hb

theorem at_origin (h : c.Frame) (i j : Fin n) : b i j c.z * c.κ j = δ i j := by
  have he := (hb.mul i j).self_of_nhds
  simpa [h.principal,δ,ite_mul,mul_ite] using he

theorem nonzero (h : c.Frame) (i : Fin n) : c.κ i ≠ 0 := by
  have he := hb.at_origin h i i
  rintro hh
  simp [hh,δ] at he

theorem entry (h : c.Frame) (i j : Fin n) : b i j c.z = δ i j * (c.κ i)⁻¹ := by
  apply mul_right_cancel₀ (hb.nonzero h j)
  rw [hb.at_origin h]
  by_cases hij : i = j
  · subst j; simp [δ,hb.nonzero h i]
  · simp [δ,hij]

theorem first (h : c.Frame) (i j : Fin n) (v : U) :
    D v (b i j) c.z = -((c.κ i)⁻¹ * (c.κ j)⁻¹) * D v (c.A i j) c.z := by
  have hd (l : Fin n) : DifferentiableAt ℝ (fun y => b i l y * c.A l j y) c.z :=
    (diff (hb.reg i l)).mul (diff (h.Areg l j))
  have he := D_congr v (hb.mul i j)
  rw [D_const,D_sum _ hd] at he
  simp only [D_mul _ (diff (hb.reg _ _)) (diff (h.Areg _ _)),hb.entry h,h.principal,
    Finset.sum_add_distrib] at he
  simp [δ,ite_mul,mul_ite] at he
  apply mul_right_cancel₀ (hb.nonzero h j)
  rw [show -((c.κ i)⁻¹ * (c.κ j)⁻¹) * D v (c.A i j) c.z * c.κ j =
      -((c.κ i)⁻¹ * D v (c.A i j) c.z) by
        have := hb.nonzero h j
        field_simp]
  linarith

theorem second (h : c.Frame) (i j : Fin n) (v : U) :
    D v (D v (b i j)) c.z = (c.κ i)⁻¹ * (c.κ j)⁻¹ *
      (-D v (D v (c.A i j)) c.z + 2 * ∑ l,
        (c.κ l)⁻¹ * D v (c.A i l) c.z * D v (c.A l j) c.z) := by
  have hd (l : Fin n) : ContDiffAt ℝ ∞ (fun y => b i l y * c.A l j y) c.z :=
    (hb.reg i l).mul (h.Areg l j)
  have he := DD_congr v v (hb.mul i j)
  rw [DD_sum _ _ hd] at he
  have hzero : D v (fun _ => δ i j) = fun _ => 0 := by funext y; exact D_const y v _
  rw [hzero,D_const] at he
  simp only [DD_mul _ _ (hb.reg _ _) (h.Areg _ _),hb.entry h,h.principal,
    Finset.sum_add_distrib] at he
  simp [δ,ite_mul,mul_ite] at he
  have hh : ∑ l, D v (b i l) c.z * D v (c.A l j) c.z =
      -(c.κ i)⁻¹ * ∑ l, (c.κ l)⁻¹ * D v (c.A i l) c.z * D v (c.A l j) c.z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hb.first h]; ring
  rw [hh] at he
  apply mul_right_cancel₀ (hb.nonzero h j)
  rw [mul_right_comm ((c.κ i)⁻¹ * (c.κ j)⁻¹) _ (c.κ j),mul_assoc (c.κ i)⁻¹ (c.κ j)⁻¹,inv_mul_cancel₀ (hb.nonzero h j)]
  linarith

end Inverse

end ParabolicCurvature.Evolution
