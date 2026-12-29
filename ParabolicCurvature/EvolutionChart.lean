import ParabolicCurvature.EvolutionCalculus
import Mathlib.Tactic.LinearCombination

/-! # A local space-time chart for Section 4

Take graph coordinates over the tangent space at the point of calculation,
with orthonormal principal directions at the origin. Thus the spatial
derivatives of the immersion of orders two and three are normal at that point.
The graph coordinates are chosen on one slice and transported by the flow.
In curved ambient spaces the normal frame consists of the Gauss map and
the position vector. The coefficient K is zero in Euclidean space.
-/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

@[simp] theorem D_const (a v : U) (x : V) : D v (fun _ => x) a = 0 := by simp [D]

abbrev MatrixField (U : Type) (n : ℕ) := Fin n → Fin n → U → ℝ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def field (A : MatrixField U n) (y : U) : Mat n := fun i j => A i j y

structure Chart (n : ℕ) (U V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  z : U
  t : U
  e : Fin n → U
  X : U → V
  N : U → V
  B : V →L[ℝ] V →L[ℝ] ℝ
  K : ℝ
  σ : ℝ
  κ : Fin n → ℝ
  A : MatrixField U n

namespace Chart

variable (c : Chart n U V)

def E (i : Fin n) := D (c.e i) c.X c.z

def acc (i j : Fin n) := D (c.e i) (D (c.e j) c.X) c.z

def g (i j : Fin n) (y : U) := c.B (D (c.e i) c.X y) (D (c.e j) c.X y)

def h (i j : Fin n) (y : U) := c.B (D (c.e i) c.X y) (D (c.e j) c.N y)

def border (i : Fin n) := -(c.σ * c.κ i) • c.N c.z - c.K • c.X c.z

def δ (i j : Fin n) : ℝ := if i = j then 1 else 0

/-- The assumptions concern only local frame relations, the Weingarten equation
and the graph coordinates. They include no time or curvature evolution law. -/
structure Frame : Prop where
  Xreg : ContDiffAt ℝ ∞ c.X c.z
  Nreg : ContDiffAt ℝ ∞ c.N c.z
  Areg : ∀ i j, ContDiffAt ℝ ∞ (c.A i j) c.z
  sym : ∀ u v, c.B u v = c.B v u
  sign : c.σ * c.σ = 1
  curv : c.K = 0 ∨ c.K = 1 ∨ c.K = -1
  unit : ∀ᶠ y in 𝓝 c.z, c.B (c.N y) (c.N y) = c.σ
  perp : ∀ i, ∀ᶠ y in 𝓝 c.z, c.B (D (c.e i) c.X y) (c.N y) = 0
  radial : c.K ≠ 0 → ∀ᶠ y in 𝓝 c.z, c.B (c.X y) (c.N y) = 0
  radialE : c.K ≠ 0 → ∀ i, ∀ᶠ y in 𝓝 c.z, c.B (D (c.e i) c.X y) (c.X y) = 0
  basis : ∀ i j, c.B (c.E i) (c.E j) = δ i j
  expand : ∀ v, v = (∑ i, c.B (c.E i) v • c.E i) +
    (c.σ * c.B (c.N c.z) v) • c.N c.z + (c.K * c.B (c.X c.z) v) • c.X c.z
  principal : ∀ i j, c.A i j c.z = δ i j * c.κ j
  weingarten : ∀ j, ∀ᶠ y in 𝓝 c.z,
    D (c.e j) c.N y = ∑ i, c.A i j y • D (c.e i) c.X y
  graph2 : ∀ i j k, c.B (c.E i) (c.acc j k) = 0
  graph3 : ∀ i j k l,
    c.B (c.E i) (D (c.e j) (D (c.e k) (D (c.e l) c.X)) c.z) = 0

variable {c}

theorem Frame.Ni (h : c.Frame) (i : Fin n) : D (c.e i) c.N c.z = c.κ i • c.E i := by
  rw [(h.weingarten i).self_of_nhds]
  simp [h.principal,δ,E,ite_mul,ite_smul]

theorem Frame.perpE (h : c.Frame) (i : Fin n) : c.B (c.E i) (c.N c.z) = 0 :=
  (h.perp i).self_of_nhds

theorem Frame.Nacc (h : c.Frame) (i j : Fin n) :
    c.B (c.N c.z) (c.acc i j) = -(δ i j * c.κ j) := by
  have he : (fun y => c.B (D (c.e j) c.X y) (c.N y)) =ᶠ[𝓝 c.z] fun _ => 0 := h.perp j
  have hh := D_congr (c.e i) he
  rw [D_const] at hh
  rw [D_pair _ _ (diff (regD h.Xreg _)) (diff h.Nreg),h.Ni] at hh
  change c.B (c.E j) (c.κ i • c.E i) + c.B (c.acc i j) (c.N c.z) = 0 at hh
  rw [map_smul,smul_eq_mul,h.basis,h.sym (c.acc i j)] at hh
  by_cases hij : i = j
  · subst j; simp [δ] at hh ⊢; linarith
  · simp [δ,hij,Ne.symm hij] at hh ⊢; exact hh

theorem Frame.Xacc (h : c.Frame) (i j : Fin n) :
    c.K * c.B (c.X c.z) (c.acc i j) = -c.K * δ i j := by
  by_cases hK : c.K = 0
  · simp [hK]
  have he : (fun y => c.B (D (c.e j) c.X y) (c.X y)) =ᶠ[𝓝 c.z] fun _ => 0 := h.radialE hK j
  have hh := D_congr (c.e i) he
  rw [D_const] at hh
  rw [D_pair _ _ (diff (regD h.Xreg _)) (diff h.Xreg)] at hh
  change c.B (c.E j) (c.E i) + c.B (c.acc i j) (c.X c.z) = 0 at hh
  rw [h.sym (c.E j),h.basis,h.sym (c.acc i j)] at hh
  linear_combination c.K * hh

theorem Frame.gaussian (h : c.Frame) (i j : Fin n) :
    c.acc i j = δ i j • c.border j := by
  have he := h.expand (c.acc i j)
  simp only [h.graph2,zero_smul,Finset.sum_const_zero,zero_add,h.Nacc,h.Xacc] at he
  rw [he,border]
  module

theorem Frame.normal_second (h : c.Frame) (i j : Fin n) :
    D (c.e i) (D (c.e j) c.N) c.z =
      (∑ l, D (c.e i) (c.A l j) c.z • c.E l) + c.κ j • c.acc i j := by
  have hd (l : Fin n) : DifferentiableAt ℝ (fun y => c.A l j y • D (c.e l) c.X y) c.z := (diff (h.Areg l j)).smul (diff (regD h.Xreg (c.e l)))
  have he : D (c.e j) c.N =ᶠ[𝓝 c.z] fun y => ∑ l, c.A l j y • D (c.e l) c.X y :=
    h.weingarten j
  rw [D_congr (c.e i) he,D_sum _ hd]
  simp only [D_smul _ (diff (h.Areg _ _)) (diff (regD h.Xreg _)),h.principal,
    Finset.sum_add_distrib]
  simp [δ,E,acc,ite_mul,ite_smul,add_comm]

end Chart

end ParabolicCurvature.Evolution
