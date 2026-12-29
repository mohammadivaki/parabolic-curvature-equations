import ParabolicCurvature.DirectCharts
import ParabolicCurvature.EuclideanFlow

/-! # The direct support flow in Theorems 3.7 and 3.13 -/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T q : ℝ} {F : (Fin n → ℝ) → ℝ} {ψ : Ambient n → ℝ}
    {G : Point n → ℝ} {Ω : Set (Point n)} {u : ℝ → Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000


theorem direct_support_flow (C : DirectCharts F ψ q a G Ω)
    (E : ExtendedSpeed .direct F (powerDatum ψ q) G Ω) (hF : Assumption31i F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (B : Barriers (powerDatum ψ q) a b) (A : Slab.DirectEstimate F ψ q a b) :
    ∃ u v, u 0 = (fun _ ↦ a) ∧ Global G Ω u ∧
      (∀ w, Global G Ω w → w 0 = (fun _ ↦ a) → EqOn u w (Ici 0)) ∧
      Converges u v ∧ ∃ M : EuclideanSurface n, (∀ x, M.s x = v x.val) ∧
        ∀ x, ‖M.X x.val‖ ∈ Icc a b ∧ F (M.κ x) = M.s x ^ (1-q) * ψ x.val := by
  obtain ⟨u,v,hu,H,hunique,hv,hs⟩ :=
    flow_of_control E hF hi B (C.control E hF B A)
  obtain ⟨M,hM,hb⟩ := support_model hs.1
    (fun x ↦ E.spectral.strict (hs.2 x).1)
  subst v
  refine ⟨u,M.s,hu,H,hunique,hv,fromSupport M hb,fromSupport_s M hb,fun x ↦ ?_⟩
  have hh := limit_height E hF B H hu hv x
  rw [data_position] at hh
  have he := (hs.2 x).2
  rw [E.spectral.represents.value _ (hs.2 x).1 _ (data_radii M hb x),
    Law.zero,data_position,powerDatum] at he
  rw [fromSupport_s]
  refine ⟨hh.2,he.trans ?_⟩
  exact congrArg (_ * ·) (angular_val ψ x)

theorem direct_solution (E : ExtendedSpeed .direct F (powerDatum ψ q) G Ω)
    (hF : Assumption31i F) (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (hq : 2 < q) (hψ : PositiveSmooth ψ)
    (C : ∀ a b, Barriers (powerDatum ψ q) a b → DirectCharts F ψ q a G Ω)
    (A : ∀ a b : ℝ, 0 < a → a < b → Slab.DirectEstimate F ψ q a b) :
    ∃ M : EuclideanSurface n, ∀ x, F (M.κ x) = M.s x ^ (1-q) * ψ x.val := by
  obtain ⟨a,b,B⟩ := power_barriers (by exact_mod_cast hF.dimension_pos) hq hψ
  obtain ⟨_,_,_,_,_,_,M,_,hM⟩ :=
    direct_support_flow (C a b B) E hF hi B (A a b B.inner B.order)
  exact ⟨M,fun x ↦ (hM x).2⟩

theorem theorem_3_7_of_charts (E : ExtendedSpeed .direct F (powerDatum ψ q) G Ω)
    (C : ∀ a b, Barriers (powerDatum ψ q) a b → DirectCharts F ψ q a G Ω)
    (hF : Assumption31i F) (hi : Assumption31ii F) (hq : 2 < q) (hψ : PositiveSmooth ψ) :
    ∃ M : EuclideanSurface n, ∀ x, F (M.κ x) = M.s x ^ (1-q) * ψ x.val :=
  direct_solution E hF hi.inverse_concave hq hψ C
    (fun _ _ ha hab ↦ Slab.round_estimate_3_7 hF hi ha hab hq hψ)

theorem theorem_3_13_of_charts (E : ExtendedSpeed .direct F (powerDatum ψ q) G Ω)
    (C : ∀ a b, Barriers (powerDatum ψ q) a b → DirectCharts F ψ q a G Ω)
    (hF : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (hq : 2 < q) (hψ : PositiveSmooth ψ)
    (ht : Lambda F ∧ SphericalTest ψ q 1 ∨ SphericalTest ψ q ((q-1)/q)) :
    ∃ M : EuclideanSurface n, ∀ x, F (M.κ x) = M.s x ^ (1-q) * ψ x.val :=
  direct_solution E hF hi hq hψ C
    (fun _ _ ha hab ↦ Slab.round_estimate_3_13 hF hc hi ha hab hq hψ ht)

end Analysis

end ParabolicCurvature
