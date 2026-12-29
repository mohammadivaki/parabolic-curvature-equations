import ParabolicCurvature.EvolutionLog

/-! # A compact time interval of a strictly convex motion

The points of M are space-time points. The principal curvatures can be
ordered continuously. No continuous choice of the principal frame is needed.
The patches need only follow the spatial coordinate lines and the past
time ray through their center. -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

open Curvature

variable {n : ℕ} {M U V : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (Fin n → ℝ) → ℝ}

def Chart.InPast (c : Chart n U V) (P : U → Prop) : Prop :=
  (∀ᶠ t : ℝ in 𝓝[>] 0, P (c.z + t • (-c.t))) ∧
  ∀ i, ∀ᶠ t : ℝ in 𝓝 0, P (c.z + t • c.e i)

theorem Chart.InPast.maximum {c : Chart n U V} {P : U → Prop} {g : U → ℝ}
    (h : c.InPast P) (hh : ∀ y, P y → g y ≤ g c.z) : PastMax c g :=
  ⟨h.1.mono fun _ hy => hh _ hy,fun i => (h.2 i).mono fun _ hy => hh _ hy⟩

structure Slab (M U V : Type) [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (Fin n → ℝ) → ℝ) where
  chart : M → Chart n U V
  radial : ∀ x, (chart x).Radial
  datum : ∀ x, Datum (radial x)
  speed : ∀ x, Curvature (chart x)
  inv : M → MatrixField U n
  frame : ∀ x, (chart x).Frame
  initial : Set M
  motion : ∀ x ∉ initial, (chart x).Motion (velocity (datum x) (speed x))
  inverse : ∀ x, Inverse (chart x) (inv x)
  spectral : ∀ x, IsSpectral (speed x).F F
  convex : ∀ x, (chart x).κ ∈ gammaPlus n
  continuous : Continuous (fun x => (chart x).κ)
  radial_cont : Continuous (fun x => (radial x).theta (chart x).z)
  patch : M → U → M
  /-- The trace and the radial function are scalars. Each directional
  normal curvature lies below a principal curvature at the same point. -/
  compatible : ∀ x ∉ initial, (chart x).InPast fun y =>
    traceB (inv x) y = traceB (inv (patch x y)) (chart (patch x y)).z ∧
    (radial x).theta y = (radial (patch x y)).theta (chart (patch x y)).z ∧
    ∀ i, ∃ j, (chart x).h i i y / (chart x).g i i y ≤ (chart (patch x y)).κ j

namespace Slab

variable (S : Slab M U V F)

def B (x : M) := traceB (S.inv x) (S.chart x).z
def theta (x : M) := (S.radial x).theta (S.chart x).z
def g (x : M) := (S.datum x).value (S.chart x).z
def κ (x : M) := (S.chart x).κ

theorem B_eq (x : M) : S.B x = ∑ i, (S.κ x i)⁻¹ :=
  (S.inverse x).trace_eq (S.frame x)

theorem B_cont : Continuous S.B := by
  simp_rw [funext S.B_eq]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp S.continuous).inv₀ (fun x => (S.convex x i).ne')

theorem value (x : M) : (S.speed x).value (S.chart x).z = F (S.κ x) :=
  (S.speed x).spectral_value (S.frame x) (S.spectral x) (S.convex x)

theorem lower_of_trace {R : ℝ} (hB : ∀ x, S.B x ≤ R) (x : M) (i : Fin n) :
    R⁻¹ ≤ S.κ x i :=
  principal_lower (S.frame x) (S.inverse x) (S.convex x) (hB x) i

theorem trace_maximum (p : ℝ → ℝ → ℝ) {x : M} (hx : x ∉ S.initial)
    (hm : ∀ y, p (S.B y) (S.theta y) ≤ p (S.B x) (S.theta x)) :
    PastMax (S.chart x) (fun y => p (traceB (S.inv x) y) ((S.radial x).theta y)) := by
  apply (S.compatible x hx).maximum
  intro y hy
  rw [hy.1,hy.2.1]
  exact hm (S.patch x y)

theorem top_maximum {x : M} {i : Fin n} (hx : x ∉ S.initial)
    (hm : ∀ y j, S.κ y j ≤ S.κ x i) :
    PastMax (S.chart x) (fun y => (S.chart x).h i i y / (S.chart x).g i i y) := by
  let c := S.chart x
  have hf : c.Frame := S.frame x
  have hg : c.g i i c.z = 1 := (hf.basis i i).trans (by simp [Chart.δ])
  have hh : c.h i i c.z = c.κ i := by
    change c.B (c.E i) (D (c.e i) c.N c.z) = _
    rw [hf.Ni,map_smul,smul_eq_mul,hf.basis]
    simp [Chart.δ]
  apply (S.compatible x hx).maximum
  intro y hy
  obtain ⟨j,hj⟩ := hy.2.2 i
  rw [hh,hg,div_one]
  exact hj.trans (hm (S.patch x y) j)

variable [CompactSpace M] {A R H δ : ℝ}

theorem trace_bound (h₀ : ∀ x ∈ S.initial, S.B x ≤ A)
    (h : ∀ x ∉ S.initial, PastMax (S.chart x) (traceB (S.inv x)) → S.B x ≤ R)
    (y : M) : S.B y ≤ max A R := by
  obtain ⟨x,_,hm⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩
    S.B_cont.continuousOn
  refine (hm (show y ∈ univ from trivial)).trans ?_
  by_cases hx : x ∈ S.initial
  · exact le_max_of_le_left (h₀ x hx)
  exact le_max_of_le_right (h x hx (S.trace_maximum (fun u _ => u) hx
    (fun z => hm (show z ∈ univ from trivial))))

theorem weighted_trace_bound (hn : 0 < n) (hδ : 0 < δ) (hd : ∀ x, 2 * δ ≤ S.theta x)
    (hH : ∀ x, S.theta x ≤ H) (hA : 0 ≤ A)
    (h₀ : ∀ x ∈ S.initial, S.B x ≤ A)
    (h : ∀ x ∉ S.initial,
      PastMax (S.chart x) (fun y => traceB (S.inv x) y / ((S.radial x).theta y - δ)) →
        S.B x ≤ R) (y : M) : S.B y ≤ max A R / δ * H := by
  have hh (x : M) : δ ≤ S.theta x - δ := by linarith [hd x]
  have hp (x : M) := hδ.trans_le (hh x)
  have hb (x : M) : 0 < S.B x := trace_pos (S.inverse x) (S.frame x) (S.convex x) hn
  have hc : Continuous (fun x => logTest δ (S.B x) (S.theta x)) :=
    (S.B_cont.log (fun x => (hb x).ne')).add
      (((S.radial_cont.sub continuous_const).log (fun x => (hp x).ne')).neg)
  obtain ⟨x,_,hw⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ hc.continuousOn
  have hm := (logTest_max_iff hb (fun z => sub_pos.mp (hp z))).mp hw
  have hx : S.B x ≤ max A R := by
    by_cases hx : x ∈ S.initial
    · exact le_max_of_le_left (h₀ x hx)
    exact le_max_of_le_right (h x hx (S.trace_maximum (fun u v => u / (v - δ)) hx
      (fun z => hm (show z ∈ univ from trivial))))
  have he := hA.trans (le_max_left A R)
  have ht := (hm (show y ∈ univ from trivial)).trans (div_le_div₀ he hx hδ (hh x))
  exact ((div_le_iff₀ (hp y)).mp ht).trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ hδ.le).trans (hH y)) (div_nonneg he hδ.le))

theorem top_bound (h₀ : ∀ x ∈ S.initial, ∀ i, S.κ x i ≤ A)
    (h : ∀ x ∉ S.initial, ∀ i, (∀ j, S.κ x j ≤ S.κ x i) →
      PastMax (S.chart x) (fun y => (S.chart x).h i i y / (S.chart x).g i i y) →
        S.κ x i ≤ R) (y : M) (j : Fin n) : S.κ y j ≤ max A R := by
  have hc : Continuous (fun z : M × Fin n => S.κ z.1 z.2) :=
    continuous_prod_of_discrete_right.mpr fun i => (continuous_apply i).comp S.continuous
  obtain ⟨⟨x,i⟩,_,hm⟩ := isCompact_univ.exists_isMaxOn ⟨(y,j),trivial⟩ hc.continuousOn
  have ht (z k) : S.κ z k ≤ S.κ x i := hm (show (z,k) ∈ univ from trivial)
  refine (ht y j).trans ?_
  by_cases hx : x ∈ S.initial
  · exact le_max_of_le_left (h₀ x hx i)
  exact le_max_of_le_right (h x hx i (ht x) (S.top_maximum hx ht))

end Slab
end ParabolicCurvature.Evolution
