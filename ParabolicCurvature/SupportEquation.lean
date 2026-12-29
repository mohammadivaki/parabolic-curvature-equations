import ParabolicCurvature.Gauss
import ParabolicCurvature.ParabolicConvergence

/-! # The Euclidean equations in Gauss map coordinates, including (5.5) -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis

variable {n : ℕ} {a : ℝ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}

inductive Law where
  | reciprocal
  | direct

def Law.speed : Law → ℝ → ℝ → ℝ
  | .reciprocal => fun A b => A⁻¹ - b⁻¹
  | .direct => fun A b => b - A

theorem Law.zero (L : Law) (A b : ℝ) : L.speed A b = 0 ↔ A = b := by
  cases L <;> simp [speed,sub_eq_zero,eq_comm]

theorem Law.nonnegative (L : Law) {A b : ℝ} (ha : 0 < A) (hb : A ≤ b) :
    0 ≤ L.speed A b := by
  cases L with
  | reciprocal => exact sub_nonneg.mpr (inv_anti₀ ha hb)
  | direct => exact sub_nonneg.mpr hb

variable {L : Law}

/-- G is a smooth extension of the geometric speed in the variables
(unit normal, support, support Hessian plus metric term, gradient).
The formula is imposed only on actual principal data. -/
structure Represents (L : Law) (F : (Fin n → ℝ) → ℝ) (f : PrescribedData n)
    (G : Point n → ℝ) (Ω : Set (Point n)) : Prop where
  strict : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ u : Directions n,
    data s u.val ∈ Ω → StrictJet (data s u.val)
  value : ∀ z ∈ Ω, ∀ r, Radii z r →
    G z = L.speed (F (fun i => (r i)⁻¹)) (f (z.1.2.1,position z,z.1.1))

theorem constant_radii (ha : 0 < a) (u : Directions n) :
    Radii (data (fun _ => a) u.val) (fun _ => a) := by
  obtain ⟨e,he,hf⟩ := Newton.principal_form (s:=fun _ => a)
    (fun _ => contDiffAt_const) (principal_constant u ha)
  refine ⟨fun _ => ha,e,he,?_⟩
  rw [← hf]
  funext i j
  exact Short.state_form (fun _ => a) _ _ _ (he.normal i) (he.normal j)

theorem constant_position (a : ℝ) (u : Directions n) :
    position (data (fun _ => a) u.val) = a • u.val := by
  simp [position,data,Short.state,slope]

theorem umbilic (hF : Assumption31i F) (ha : 0 < a) : F (fun _ => a⁻¹) = n/a := by
  have hh := hF.homogeneous (fun _ => 1) (fun _ => one_pos) a⁻¹ (inv_pos.mpr ha)
  simpa [Pi.smul_def,smul_eq_mul,hF.normalized,div_eq_mul_inv,mul_comm] using hh

theorem initial_sign (R : Represents L F f G Ω) (hF : Assumption31i F) (ha : 0 < a)
    (hi : ∀ x : Directions n, data (fun _ => a) x.val ∈ Ω)
    (hl : ∀ x : Directions n, n/a ≤ f (a,a • x.val,x.val)) (u : Directions n) :
    0 ≤ G (data (fun _ => a) u.val) := by
  rw [R.value _ (hi u) _ (constant_radii ha u),constant_position]
  apply Law.nonnegative
  · exact hF.positive _ (fun _ => inv_pos.mpr ha)
  · rw [umbilic hF ha]
    exact hl u

theorem solve_steady (R : Represents L F f G Ω) (hs : Steady G Ω s) :
    ∃ M : EuclideanSurface n, (∀ u, M.s u = s u.val) ∧
      ∀ u, F (M.κ u) = f (M.s u,M.X u.val,u.val) := by
  obtain ⟨B,hB,hb⟩ := support_model hs.1 (fun u => R.strict s hs.1 u (hs.2 u).1)
  subst s
  refine ⟨fromSupport B hb,fromSupport_s B hb,fun u => ?_⟩
  have hh := (hs.2 u).2
  rw [R.value _ (hs.2 u).1 _ (data_radii B hb u),L.zero,data_position] at hh
  rw [fromSupport_s]
  exact hh

end Analysis
end ParabolicCurvature
