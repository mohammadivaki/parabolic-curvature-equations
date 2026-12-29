module

public import ParabolicCurvature.Analysis.Lower

/-! # The angular equation with drift and a zeroth-order term

The forcing correction follows the construction in RadiiFlow.Linear.
The state now contains the spherical gradient as well as the value and radii.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti TauCeti.ParabolicSpaceTime

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite


structure Solves (A : Directions n → Short.Array n) (V : Directions n → Coeff n)
    (W : Response n α T) : Prop where
  solve : ∀ f, ∃ w : ℝ → Ambient n → ℝ,
    w 0 = 0 ∧ (∀ t, ContDiff ℝ 2 (w t)) ∧ ∀ (x : Directions n) (t : Icc (0:ℝ) T),
      W f (slabMk x t) = delta (w t) x.val ∧
      HasDerivWithinAt (fun s => w s x.val)
        (angular (A x) (w t) x.val + V x (lower (w t) x.val) + f (slabMk x t)) (Icc 0 T) t

attribute [local semireducible] TauCeti.ParabolicC2HolderSpace

set_option maxHeartbeats 600000 in
theorem sphere_lower (n : ℕ) (hα : 0 < α) (hα₁ : α < 1) (hl : 0 < l) (hM : 0 ≤ M) :
    ∃ τ K : ℝ, 0 < τ ∧ 0 < K ∧ ∀ {T} (hT : 0 < T), T ≤ τ →
      ∀ (A : Directions n → Short.Array n) (V : Directions n → Coeff n),
      Symbol α l M A →
      (∀ T : ℝ, ∃ v : Field n α T (Coeff n), ‖v‖ ≤ M ∧ ∀ p, v p = V p.val.space) →
      ∃ S : Source n α hT, ‖S‖ ≤ K ∧ ∀ f, ZeroInitial (S f) ∧
        ∀ (x : Directions n) (t : Icc (0:ℝ) T),
          HasDerivWithinAt (fun s => solution (S f) s x.val)
            (angular (A x) (solution (S f) t) x.val +
              V x (lower (solution (S f) t) x.val) + f (slabMk x t)) (Icc 0 T) t := by
  obtain ⟨τ,K,hτ,hK,hS⟩ := Short.sphere_solver n hα hα₁ hl hM
  obtain ⟨r,hr,hc⟩ := correct_lower n hα hα₁ hK hM
  refine ⟨min τ r,K*2,lt_min hτ hr,by positivity,?_⟩
  intro T hT ht A V hA hV
  obtain ⟨S,hs,he⟩ := hS hT (le_min_iff.mp ht).1 A hA
  obtain ⟨v,hv,hv'⟩ := hV T
  obtain ⟨L,hl',hl''⟩ := hc (le_min_iff.mp ht).2 S hs (fun f => (he f).1) v hv
  refine ⟨S.comp L,(S.opNorm_comp_le _).trans (mul_le_mul hs hl' (norm_nonneg _) hK.le),
    fun f => ⟨(he (L f)).1,?_⟩⟩
  intro x t
  have hd := (he (L f)).2 x t
  rw [hl'',hv',space_slabMk,← add_assoc] at hd
  exact hd


set_option maxHeartbeats 600000 in
theorem state_solver (n : ℕ) (hα : 0 < α) (hα₁ : α < 1) (hl : 0 < l) (hM : 0 ≤ M) :
    ∃ τ K : ℝ, 0 < τ ∧ 0 < K ∧ ∀ {T} (_ : 0 < T), T ≤ τ →
      ∀ (A : Directions n → Short.Array n) (V : Directions n → Coeff n),
      Symbol α l M A →
      (∀ T : ℝ, ∃ v : Field n α T (Coeff n), ‖v‖ ≤ M ∧ ∀ p, v p = V p.val.space) →
      ∃ W : Response n α T, ‖W‖ ≤ K ∧ Solves A V W := by
  obtain ⟨τ,K,hτ,hK,hS⟩ := sphere_lower n hα hα₁ hl hM
  obtain ⟨B,hB,hJ⟩ := projected_jet n hα hα₁.le
  obtain ⟨C,hC,hE⟩ := static_smooth hα hα₁.le
    (f := lift (n := n)) fun _ => (lift_cd n).contDiffAt
  refine ⟨τ,C * (B * K),hτ,by positivity,?_⟩
  intro T hT ht A V ha hv
  obtain ⟨S,hs,h⟩ := hS hT ht A V ha hv
  obtain ⟨J,hj,hj'⟩ := hJ hT
  obtain ⟨D,hd,hd'⟩ := hE T
  let L : Field n α T (Derivatives n) →L[ℝ] Jets n α T :=
    (ContinuousLinearMap.id ℝ (Derivatives n →L[ℝ] Point n)).compHolder₂ D
  have hL : ‖L‖ ≤ C := L.opNorm_le_bound hC.le (fun f =>
    (ContinuousLinearMap.norm_id_compHolder₂_apply_le D f).trans
      (mul_le_mul_of_nonneg_right hd' (norm_nonneg _)))
  refine ⟨L.comp (J.comp S), (L.opNorm_comp_le _).trans (mul_le_mul hL
    ((J.opNorm_comp_le _).trans (mul_le_mul hj hs (norm_nonneg _) hB.le))
    (norm_nonneg _) hC.le), ⟨fun f => ?_⟩⟩
  refine ⟨solution (S f),solution_initial (h f).1,solution_spatial _,fun x t => ⟨?_,(h f).2 x t⟩⟩
  simp only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compHolder₂_apply,
    ContinuousLinearMap.id_apply,hd,space_slabMk,hj',delta]

end ParabolicCurvature.Analysis
