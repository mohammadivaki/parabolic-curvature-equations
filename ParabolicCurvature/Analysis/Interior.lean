module

public import ParabolicCurvature.Analysis.Cylinder

/-! # Estimates on a compactly contained cylinder -/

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

theorem interior_estimate (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (he : Parabolic G Ω) (hconc : Concave G Ω) (hc : IsCompact J) (hj : J ⊆ domain Ω)
    (hu : IsOpen U) (hp : IsCompact P) (hpu : P ⊆ U) (hr : 0 < r) (m : ℕ) :
    ∃ C : ℝ, ∀ w, Cylinder G J U r w →
      ∀ x ∈ P, ‖iteratedFDeriv ℝ m (fun y => w y r) x‖ ≤ C := by
  obtain ⟨l,L,hl,hL,hpar⟩ := ellipticity ho hg he hc hj
  obtain ⟨M,hM,hm⟩ := size_bound ho hg hc hj
  have h := (evansKrylov_positiveTime_regularity (F:=operator G) (n:=n+1) (U:=U) (K:=P)
    (Ω_jet:=domain Ω) (K_jet:=J) (lam₀:=l) (Lam₀:=L) (M₂:=M) (ε:=r) (Nat.succ_pos n) hu hp hpu
    (domain_open ho) (fun x t z p A B _ _ ha hb r hr => (fiber hconc x t z p A B ha hb r hr).1)
    hc hj (eval_smooth ho hg) (by
      intro x t z p A B _ _ hs r hr
      have ha : (x,t,z,p,A) ∈ domain Ω := by simpa only [sub_zero,one_smul,zero_smul,add_zero] using! hs 0 ⟨le_rfl,zero_le_one⟩
      have hb : (x,t,z,p,B) ∈ domain Ω := by simpa only [sub_self,zero_smul,one_smul,zero_add] using! hs 1 ⟨zero_le_one,le_rfl⟩
      exact (fiber hconc x t z p A B ha hb r hr).2)
    hl hL hM hr).2 m
  obtain ⟨C,_,hC⟩ := h
  refine ⟨C,?_⟩
  intro w hw x hx
  have hr' : r ∈ Ioc (0:ℝ) r := ⟨hr,le_rfl⟩
  have hb (y : Ambient n) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) r) :
      |w y t| + ‖gradient (fun z => w z t) y‖ + |deriv (w y) t| +
        (∑ i, ∑ j, |hessianMatrix (fun z => w z t) y i j|) ≤ M := by
    rw [hw.equation y hy t ht]
    exact hm _ (hw.jets y hy t ht)
  have he' (y : Ambient n) (hy : y ∈ U) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) r) :
      IsUniformlyParabolicMatrix l L (matrix G (jetAt t (fun z => w z t) y)) :=
    hpar _ (hw.jets y hy t ht)
  have hxy := hC 0 r w (zero_add r).le hw.smooth hw.jets hw.equation he' hb
    (x,r) ⟨hx,(zero_add r).le,le_rfl⟩
  exact (spatial_le m (w:=w.uncurry) (x:=x) (T:=r)
    (hw.smooth (x,r) ⟨hpu hx,hr'⟩)).trans hxy

end EK

end ParabolicCurvature.Analysis
