import ParabolicCurvature.MotionLift
import ParabolicCurvature.EvolutionDirect

/-! # The direct motion with prescribed power of the support function -/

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


def DirectCharts (F : (Fin n → ℝ) → ℝ) (ψ : Ambient n → ℝ) (q a : ℝ)
    (G : Point n → ℝ) (Ω : Set (Point n)) : Prop :=
  ∀ T : ℝ, 0 < T → ∀ u, u 0 = (fun _ ↦ a) → Flow G Ω (Icc 0 T) u →
    ∀ t ∈ Ioo 0 T, ∃ S : MotionCharts n t F, InGaussCoordinates S u ∧
      (∀ x, (S.datum x).φ = powerDatum ψ q) ∧ (∀ x, (S.speed x).Φ = id)

theorem power_barriers (hn : 0 < n) (hq : 2 < q) (hψ : PositiveSmooth ψ) :
    ∃ a b : ℝ, Barriers (powerDatum ψ q) a b := by
  let _ := directions_nonempty n
  obtain ⟨a,b,ha,hab,hl,hu⟩ :=
    homogeneous_barriers hn (show 1-q < -1 by linarith) hψ.continuous hψ.positive
  refine ⟨a,b,ha,hab,fun x ↦ ?_,fun x ↦ ?_⟩
  · rw [powerDatum,angular_val]
    exact (hl x).le
  rw [powerDatum,angular_val]
  exact ⟨mul_pos (Real.rpow_pos_of_pos (ha.trans hab) _) (hψ.positive x),(hu x).le⟩

theorem InGaussCoordinates.direct {S : MotionCharts n T F} (M : InGaussCoordinates S u)
    (hf : ∀ x, (S.datum x).φ = powerDatum ψ q) (ho : ∀ x, (S.speed x).Φ = id)
    (E : ExtendedSpeed .direct F (powerDatum ψ q) G Ω) (hF : Assumption31i F)
    (B : Barriers (powerDatum ψ q) a b)
    (H : Flow G Ω (Icc 0 T) u) (hT : 0 < T) (h₀ : u 0 = fun _ ↦ a) :
    S.Direct ψ q a b := by
  have hb (x : Cylinder n T) := height_bounds E hF B H h₀ x.1.prop x.2
  refine ⟨M.flat,M.riemannian,M.metric,M.origin,?_,?_,hf,ho,?_⟩
  · intro x
    rw [M.support]
    exact (hb x).1
  · intro x
    rw [M.image]
    exact (hb x).2
  intro x
  have hh := (flow_sign E hF B H h₀ hT x.2).2 x.1 x.1.prop
  rw [E.spectral.represents.value _ (H.eqn x.1 x.1.prop x.2).1 _ (M.jet_radii H x),
    Law.speed,sub_nonneg] at hh
  simp only [inv_inv] at hh
  rw [Slab.g,Datum.value,Function.comp_apply,hf,args,M.support,M.image,M.normal]
  exact hh

theorem DirectCharts.control (C : DirectCharts F ψ q a G Ω)
    (E : ExtendedSpeed .direct F (powerDatum ψ q) G Ω) (hF : Assumption31i F)
    (B : Barriers (powerDatum ψ q) a b) (A : Slab.DirectEstimate F ψ q a b) :
    CurvatureControl G Ω a := by
  obtain ⟨ℓ,L,hℓ,hL,hest⟩ := A
  refine ⟨L⁻¹,ℓ⁻¹,inv_pos.mpr hL,inv_pos.mpr hℓ,?_⟩
  intro T hT u hu H t ht x
  obtain ⟨b',hb',hbT⟩ := exists_between ht.2
  have ht' := ht.1.trans_lt hb'
  obtain ⟨S,hS,hf,ho⟩ := C T hT u hu H b' ⟨ht',hbT⟩
  let p : Cylinder n b' := (⟨t,ht.1,hb'.le⟩,x)
  have H' : Flow G Ω (Icc 0 b') u :=
    H.restrict (Icc_subset_Icc_right hbT.le) (fun _ _ ↦ rfl)
  have he := hS.direct hf ho E hF B H' ht' hu
  have hh := hest S he (hS.round hu) p
  refine ⟨_,hS.jet_radii H' p,fun i ↦ ?_⟩
  exact ⟨inv_anti₀ (S.convex p i) (hh i).2,inv_anti₀ hℓ (hh i).1⟩

end Analysis

end ParabolicCurvature
