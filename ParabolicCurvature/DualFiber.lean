import ParabolicCurvature.DualOperator

/-! # Parabolicity and concavity of the dual flow -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 170000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}

variable {m : CurvedLaw} {w d χ : ℝ → ℝ} {J : Set ℝ} {f : Point n → ℝ}
open Short (projection)


theorem response_concave (hF : Assumption31i F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (S : Endomorphism n → Point n) (x : Ambient n) (b c : ℝ) (B : Prop)
    (hf : B → 0 < b) (hx : ∀ A, (S A).1.1 = x) (h1 : ∀ A, (S A).1.2.1 = 1)
    (haff : ∀ (A C : Endomorphism n) (a e : ℝ), (S (a • A + e • C)).1.2.2 =
        a • (S A).1.2.2 + e • (S C).1.2.2) :
    ConcaveOn ℝ {A | B ∧ S A ∈ rootDomain n}
      (fun A => b * (evalShape (inverseCurvature F) (S A) - c)) := by
  refine inverse_concavity hF hi {A | B ∧ S A ∈ rootDomain n} S
    (fun A C => (hx A).trans (hx C).symm)
    (fun A C a e _ => haff A C a e) (fun _ ha => ha.2) ?_ _ ?_
  · intro A hA D ht
    have he := (hx A).trans (hx D).symm
    rw [he] at ht
    exact ⟨hA.1,he ▸ hA.2.1,by rw [h1]; exact one_pos,ht⟩
  intro A hA
  exact ⟨b,c,hf hA.1,fun _ _ => rfl⟩

theorem dual_concave (hF : Assumption31i F)
    (hi : ConcaveOn ℝ (gammaPlus n) (inverseCurvature F))
    (W : Warping w d J) (χ : ℝ → ℝ) (f : Point n → ℝ) :
    Concave (dualSpeed F m w χ f) (dualDomain m w d χ J n) := by
  intro x r p
  let z : Point n := ((x.val,r,0),p)
  let Z := pull m w χ z
  have hh := response_concave hF hi (responseJet m.σ (w Z.1.2.1) (tilt m w Z) r ‖Y z‖⁻¹
    Z.1.1 (unitNormal z) Z.2) Z.1.1 (multiplier m w χ z) (f Z)⁻¹
    (z ∈ pullBase m w d χ J n) (multiplier_pos W) (fun _ => rfl) (fun _ => rfl)
    (inverse_affine m.σ (w Z.1.2.1) (tilt m w Z) r ‖Y z‖⁻¹ Z.1.1 (unitNormal z) Z.2)
  dsimp only [Z,z,dualDomain,dualSpeed,multiplier,dualShape,pullBase,pull,Y,tangential,unitNormal,Set.mem_ofPred_eq] at hh ⊢
  exact hh

end ParabolicCurvature.Analysis.Polar
