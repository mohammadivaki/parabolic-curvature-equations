import ParabolicCurvature.CurvedContinuation
import ParabolicCurvature.EvolutionCurvedSphere
import ParabolicCurvature.EvolutionCurvedHyperbolic
import ParabolicCurvature.EvolutionCurvedDeSitter
import ParabolicCurvature.DeSitterEstimate

/-! # Curvature estimates for radial graphs in the three space forms

The curvature bounds on arbitrary compact subintervals are the
geometric estimates of Sections 3 and 5. We apply them to the
principal curvatures of the radial graph and continue the resulting
scalar equation.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


namespace RadialEquation

open ParabolicCurvature.Evolution

variable {m : CurvedLaw} {R : RadialEquation F m}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {P : Type} [TopologicalSpace P] [CompactSpace P]

abbrev SliceSlab (F : (Fin n → ℝ) → ℝ) (U : Type) [NormedAddCommGroup U]
    [NormedSpace ℝ U] (t : ℝ) :=
  Slab (Icc (0:ℝ) t × Directions n) U (Ambient (n+1)) F

/-- Identify the curvatures of a radial graph on each shorter interval
with those in the local coordinates used for the evolution equations. -/
def Charts (R : RadialEquation F m) (a b : ℝ) (U : Type) [NormedAddCommGroup U]
    [NormedSpace ℝ U] (rule : ∀ t, SliceSlab F U t → Prop) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ u, R.Finite a b T u →
    (∀ t ∈ Icc 0 T, ∀ x : Directions n, u t x.val ∈ Icc a b) →
    ∀ t ∈ Ioo 0 T, ∃ S : SliceSlab F U t, rule t S ∧ Nonempty (Slab.Timed S) ∧
      ∀ z, S.κ z = R.curvature u z.1 z.2

theorem pinched_of_charts {rule : ∀ t, SliceSlab F U t → Prop}
    (A : R.Barriers a b) (H : R.Charts a b U rule)
    (hh : ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧ ∀ t (S : SliceSlab F U t),
      rule t S → Slab.Timed S → ∀ x i, S.κ x i ∈ Icc ℓ L) :
    R.Pinched a b := by
  obtain ⟨ℓ,L,hℓ,hL,hest⟩ := hh
  refine ⟨ℓ,L,hℓ,hL,?_⟩
  intro T hT u hu t ht x i
  obtain ⟨r,htr,hrT⟩ := exists_between ht.2
  obtain ⟨S,hS,⟨hs⟩,he⟩ := H T hT u hu (fun _ h => annulus A hu h) r ⟨ht.1.trans_lt htr,hrT⟩
  have hh := hest r S hS hs (⟨t,ht.1,htr.le⟩,x) i
  rwa [he] at hh

theorem pinched_sphere {R : RadialEquation F .riemannian} {f : SphericalDatum n}
    (h₁ : Assumption31i F) (h₃ : Assumption31iii F) (hp : SphericalData F f a b)
    (A : R.Barriers a b)
    (H : R.Charts a b U (fun _ S =>
      S.Curved (SphericalMotion.region hp) (SphericalMotion.prescribed f) ∧
        S.Starts (SphericalMotion.initial hp h₁))) : R.Pinched a b := by
  obtain ⟨ℓ,L,hℓ,hL,hest⟩ := Slab.round_estimate_3_2_sphere h₁ h₃ hp
  exact pinched_of_charts A H ⟨ℓ,L,hℓ,hL,fun _ S hh ht => hest S hh.1 ht hh.2⟩

theorem continuation_sphere {R : RadialEquation F .riemannian} {f : SphericalDatum n}
    (h₁ : Assumption31i F) (h₃ : Assumption31iii F) (hp : SphericalData F f a b)
    (A : R.Barriers a b) (D : R.Duality a b P)
    (H : R.Charts a b U (fun _ S =>
      S.Curved (SphericalMotion.region hp) (SphericalMotion.prescribed f) ∧
        S.Starts (SphericalMotion.initial hp h₁))) : ∃ u s, R.LongTime a b u s :=
  continuation A D (pinched_sphere h₁ h₃ hp A H)

theorem pinched_hyperbolic {R : RadialEquation F .riemannian} {f : HyperbolicDatum n}
    (h₁ : Assumption31i F) (h₂ : Assumption31ii F) (hp : HyperbolicData F f a b)
    (A : R.Barriers a b)
    (H : R.Charts a b U (fun _ S =>
      S.Curved (HyperbolicMotion.region hp) (HyperbolicMotion.prescribed f) ∧
        S.Starts (HyperbolicMotion.initial hp h₁))) : R.Pinched a b := by
  obtain ⟨ℓ,L,hℓ,hL,hest⟩ := Slab.round_estimate_3_2_hyperbolic h₁ h₂ hp
  exact pinched_of_charts A H ⟨ℓ,L,hℓ,hL,fun _ S hh ht => hest S hh.1 ht hh.2⟩

theorem continuation_hyperbolic {R : RadialEquation F .riemannian} {f : HyperbolicDatum n}
    (h₁ : Assumption31i F) (h₂ : Assumption31ii F) (hp : HyperbolicData F f a b)
    (A : R.Barriers a b) (D : R.Duality a b P)
    (H : R.Charts a b U (fun _ S =>
      S.Curved (HyperbolicMotion.region hp) (HyperbolicMotion.prescribed f) ∧
        S.Starts (HyperbolicMotion.initial hp h₁))) : ∃ u s, R.LongTime a b u s :=
  continuation A D (pinched_hyperbolic h₁ h₂ hp A H)

theorem pinched_deSitter {R : RadialEquation F .deSitter} {f : DeSitterDatum n}
    (h₁ : Assumption31i F) (h₄ : Assumption31iv F) (hp : DeSitterData F f a b)
    (A : R.Barriers a b)
    (H : R.Charts a b U (fun _ S =>
      S.DeSitterReciprocal a b (DeSitterMotion.prescribed f) ∧ S.StartsOuter b)) : R.Pinched a b := by
  obtain ⟨ℓ,L,hℓ,hL,hest⟩ := Slab.round_estimate_3_2_deSitter h₁ h₄ hp
  exact pinched_of_charts A H ⟨ℓ,L,hℓ,hL,fun _ S hh ht => hest S hh.1 ht hh.2⟩

theorem continuation_deSitter {R : RadialEquation F .deSitter} {f : DeSitterDatum n}
    (h₁ : Assumption31i F) (h₄ : Assumption31iv F) (hp : DeSitterData F f a b)
    (A : R.Barriers a b) (D : R.Duality a b P)
    (H : R.Charts a b U (fun _ S =>
      S.DeSitterReciprocal a b (DeSitterMotion.prescribed f) ∧ S.StartsOuter b)) : ∃ u s, R.LongTime a b u s :=
  continuation A D (pinched_deSitter h₁ h₄ hp A H)

open Real HyperbolicMotion

variable {q c : ℝ} {ψ : Ambient (n+1) → ℝ}

private theorem pinched_of_power_bounds {R : RadialEquation F .deSitterPower}
    (B : Slab.PowerBounds F ψ q a b c) (A : R.Barriers a b)
    (H : R.Charts a b U (fun _ S => S.PowerMotion ψ q a b c)) : R.Pinched a b := by
  obtain ⟨ℓ,L,hℓ,hL,hest⟩ := B
  exact pinched_of_charts A H ⟨ℓ,L,hℓ,hL,fun _ S hs ht => hest S hs ht⟩

theorem pinched_power {R : RadialEquation F .deSitterPower}
    (hF : Assumption39 F) (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hq : q < 0) (h : HyperbolicTest ψ q)
    (hl : ∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a)
    (A : R.Barriers a b)
    (H : R.Charts a b U (fun _ S => S.PowerMotion ψ q a b c)) : R.Pinched a b :=
  pinched_of_power_bounds (Slab.power_bounds hF ha hab hc hq h hl) A H

theorem continuation_power {R : RadialEquation F .deSitterPower}
    (hF : Assumption39 F) (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hq : q < 0) (h : HyperbolicTest ψ q)
    (hl : ∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a)
    (A : R.Barriers a b) (D : R.Duality a b P)
    (H : R.Charts a b U (fun _ S => S.PowerMotion ψ q a b c)) :
    ∃ u s, R.LongTime a b u s :=
  continuation A D (pinched_power hF ha hab hc hq h hl A H)

theorem continuation_power_concave {R : RadialEquation F .deSitterPower}
    (hF : Assumption39 F) (ha : 0 < a) (hab : a < b) (hc : 0 < c)
    (hq : q < 0) (h : HyperbolicTest ψ q)
    (hl : ∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a)
    (A : R.Barriers a b) (D : R.Primal a b P)
    (H : R.Charts a b U (fun _ S => S.PowerMotion ψ q a b c)) :
    ∃ u s, R.LongTime a b u s :=
  continuation_concave A D (pinched_power hF ha hab hc hq h hl A H)

/-- Choose the outer radius and the factor in Section 5.3 before
forming the equation for the radial graph. -/
theorem continuation_3_16 (hF : Assumption39 F) (ha : 0 < a) (hq : q < 0)
    (h : HyperbolicTest ψ q) :
    ∃ b c : ℝ, a < b ∧ 0 < c ∧
      (∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a) ∧
      (∀ u : Directions n, n * tanh b < c * cosh b ^ (1-q) * ψ (point b u.val)) ∧
      ∀ {P U : Type} [TopologicalSpace P] [CompactSpace P] [NormedAddCommGroup U]
        [NormedSpace ℝ U] (R : RadialEquation F .deSitterPower),
        R.Barriers a b → R.Duality a b P →
        R.Charts a b U (fun _ S => S.PowerMotion ψ q a b c) →
        ∃ u s, R.LongTime a b u s := by
  obtain ⟨b,c,hab,hc,hl,hu,B⟩ := Slab.round_estimate_3_16 hF ha hq h
  exact ⟨b,c,hab,hc,hl,hu,fun _ A D H =>
    continuation A D (pinched_of_power_bounds B A H)⟩

end RadialEquation

end ParabolicCurvature.Analysis
