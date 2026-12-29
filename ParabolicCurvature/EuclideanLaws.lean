import ParabolicCurvature.GraphSlab
import ParabolicCurvature.DirectFlow

/-! # The two Euclidean motions from their spectral speed functions -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ} {f φ : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {x : Directions n}
    {L : Law} {u : ℝ → Ambient n → ℝ} {Φ : ℝ → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

variable {P : PrescribedData n} {q : ℝ} {ψ : Ambient n → ℝ}

theorem reciprocal_charts (hp : EuclideanData P a b) (hf : Agrees f P a b) :
    ChartLaw .reciprocal f (ParabolicCurvature.Evolution.phi P) (fun y => -y⁻¹) a b := by
  refine ⟨fun _ h => phi_smooth hp h,?_,?_⟩
  · intro s y z r hr
    simp only [ParabolicCurvature.Evolution.phi,angle_smul z hr]
    simp [angle]
  · rintro ⟨s,x,v⟩ ⟨hs,hx,hv⟩ r
    let z : Directions n := ⟨v,hv⟩
    change r⁻¹ - (f (s,x,z.val))⁻¹ = ParabolicCurvature.Evolution.phi P (s,x,z.val) - -r⁻¹
    rw [phi_eq,hf s hs x hx z,inv_inv]
    ring

def reciprocal_realization (E : ExtendedSpeed .reciprocal F f G Ω)
    (M : MatrixSpeed F (fun y => -y⁻¹)) (hF : Assumption31i F)
    (hp : EuclideanData P a b) (hf : Agrees f P a b) : Realization F P a b where
  G := G
  Ω := Ω
  f := f
  extended := E
  agrees := hf
  charts T hT u h₀ H t ht := by
    obtain ⟨S,hS,hφ,hΦ⟩ := graph_charts E hF (barriers_of_agrees hp hf)
      (reciprocal_charts hp hf) M hT H h₀ ht
    exact ⟨S,hS,hφ,hΦ⟩

theorem theorem_3_2_euclidean (E : ExtendedSpeed .reciprocal F f G Ω)
    (M : MatrixSpeed F (fun y => -y⁻¹)) (hF : Assumption31i F) (hi : Assumption31ii F)
    (hp : EuclideanData P a b) (hf : Agrees f P a b) :
    ∃ S : EuclideanSurface n, ∀ x, ‖S.X x.val‖ ∈ Icc a b ∧
      F (S.κ x) = (P (S.s x,S.X x.val,x.val))⁻¹ := by
  obtain ⟨_,_,_,_,_,_,S,_,hS⟩ :=
    euclidean_support_flow (reciprocal_realization E M hF hp hf) hF hi hp
  exact ⟨S,hS⟩

theorem power_charts (E : ExtendedSpeed .direct F (powerDatum ψ q) G Ω)
    (M : MatrixSpeed F id) (hF : Assumption31i F) (hψ : PositiveSmooth ψ)
    (a b : ℝ) (B : Barriers (powerDatum ψ q) a b) : DirectCharts F ψ q a G Ω := by
  have A : ChartLaw .direct (powerDatum ψ q) (powerDatum ψ q) id a b := by
    refine ⟨fun _ h => (powerDatum_reg hψ q B.inner h).2,?_,fun _ _ _ => rfl⟩
    intro s y z r hr
    simp only [powerDatum,angular,angle_smul z hr]
    simp [angle]
  exact fun _ hT _ h₀ H _ ht => graph_charts E hF B A M hT H h₀ ht

theorem theorem_3_7 (E : ExtendedSpeed .direct F (powerDatum ψ q) G Ω)
    (M : MatrixSpeed F id) (hF : Assumption31i F) (hi : Assumption31ii F)
    (hq : 2 < q) (hψ : PositiveSmooth ψ) :
    ∃ S : EuclideanSurface n, ∀ x, F (S.κ x) = S.s x ^ (1-q) * ψ x.val :=
  theorem_3_7_of_charts E (power_charts E M hF hψ) hF hi hq hψ

theorem theorem_3_13 (E : ExtendedSpeed .direct F (powerDatum ψ q) G Ω)
    (M : MatrixSpeed F id) (hF : Assumption31i F) (hc : ConcaveOn ℝ (gammaPlus n) F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (hq : 2 < q) (hψ : PositiveSmooth ψ)
    (ht : Lambda F ∧ SphericalTest ψ q 1 ∨ SphericalTest ψ q ((q-1)/q)) :
    ∃ S : EuclideanSurface n, ∀ x, F (S.κ x) = S.s x ^ (1-q) * ψ x.val :=
  theorem_3_13_of_charts E (power_charts E M hF hψ) hF hc hi hq hψ ht

end Analysis
end ParabolicCurvature
