module

public import ParabolicCurvature.Analysis.CompactJets

/-! # Evans–Krylov and Schauder estimates on annuli -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti.PDE
open scoped Matrix.Norms.Elementwise

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open LabelFlow Continuation

variable {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {u v : ℝ → Ambient n → ℝ} {I J : Set ℝ} {R : ℝ}

open Radial.SmoothSymbol (sym sym_hessian sym_apply raw_apply)

namespace EK

variable {q : Jet n} {x : Ambient n} {f : Ambient n → ℝ} {K : Set (Point n)}
    {A B : Mat n} {r a b : ℝ} {J : Set (Jet n)}

variable {U P : Set (Ambient n)}

theorem spatial_le (m : ℕ) {w : Ambient n × ℝ → ℝ} (h : ContDiffAt ℝ ∞ w (x,T)) :
    ‖iteratedFDeriv ℝ m (fun y => w (y,T)) x‖ ≤ ‖iteratedFDeriv ℝ m w (x,T)‖ := by
  let L := ContinuousLinearMap.inl ℝ (Ambient n) ℝ
  let F := fun a => w (a + (0,T))
  have he (y) : L y + (0,T) = (y,T) := by change (y,(0:ℝ)) + (0,T) = _; simp
  have hh : ContDiffAt ℝ m F (L x) := by
    have hh' : ContDiffAt ℝ m w (L x + (0,T)) := by rw [he]; exact h.of_le (by simp)
    exact hh'.comp (L x) (contDiffAt_id.add contDiffAt_const)
  obtain ⟨S,hs,hx,hS⟩ := hh.contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ _),univ_inter] at hS
  have hc := (hs.preimage L.continuous).uniqueDiffOn (𝕜:=ℝ)
  have hg := L.iteratedFDerivWithin_comp_right hS hs.uniqueDiffOn hc hx (i:=m) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hc (hh.comp x L.contDiff.contDiffAt) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn hh hx] at hg
  have hh' : (fun y => w (y,T)) = F ∘ L := by funext y; simp only [F,Function.comp_apply,he]
  rw [hh',hg]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  unfold F
  rw [iteratedFDeriv_comp_add_right m (0,T),he]
  simp [L,ContinuousLinearMap.norm_inl]

structure Cylinder (G : Point n → ℝ) (J : Set (Jet n)) (U : Set (Ambient n))
    (r : ℝ) (w : Ambient n → ℝ → ℝ) : Prop where
  smooth : ∀ z ∈ U ×ˢ Ioc (0:ℝ) r, ContDiffAt ℝ ∞ w.uncurry z
  jets : ∀ x ∈ U, ∀ t ∈ Ioc (0:ℝ) r, jetAt t (fun y => w y t) x ∈ J
  equation : ∀ x ∈ U, ∀ t ∈ Ioc (0:ℝ) r, deriv (w x) t = eval G (jetAt t (fun y => w y t) x)

end EK

end ParabolicCurvature.Analysis
