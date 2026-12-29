module

public import ParabolicCurvature.Parabolic
public import ChristoffelMinkowski.SmoothSymbolForm
public import ChristoffelMinkowski.RayDerivatives
public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InteriorRegularity

/-! # The uniformly parabolic extension to an annulus

A solution is constant on rays. The additional radial derivative vanishes
on this extension and gives ellipticity in the missing direction. -/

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

def Concave (G : Point n → ℝ) (Ω : Set (Point n)) : Prop :=
  ∀ x : Directions n, ∀ z : ℝ, ∀ p : Ambient n,
    ConcaveOn ℝ {A : Endomorphism n | ((x.val,z,A),p) ∈ Ω} (fun A => G ((x.val,z,A),p))

namespace EK

abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ
abbrev Jet (n : ℕ) := Ambient n × ℝ × ℝ × Ambient n × Mat n

def radii (x : Ambient n) (z : ℝ) (A : Mat n) :=
  shapeL (unit x) (z,0,‖x‖^2 • sym n A)

def model (q : Jet n) : Point n :=
  ((unit q.1,q.2.2.1,radii q.1 q.2.2.1 q.2.2.2.2),‖q.1‖ • q.2.2.2.1)

def domain (Ω : Set (Point n)) : Set (Jet n) := {q | q.1 ≠ 0 ∧ model q ∈ Ω}

def operator (G : Point n → ℝ) (x : Ambient n) (t z : ℝ) (p : Ambient n) (A : Mat n) :=
  G (model (x,t,z,p,A)) + sym n A (unit x) (unit x)

def eval (G : Point n → ℝ) (q : Jet n) :=
  operator G q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

variable {q : Jet n} {x : Ambient n} {f : Ambient n → ℝ} {K : Set (Point n)}
    {A B : Mat n} {r a b : ℝ} {J : Set (Jet n)}

theorem model_smooth (h : q.1 ≠ 0) : ContDiffAt ℝ ∞ model q := by
  have hx : ContDiffAt ℝ ∞ (fun w : Jet n => unit w.1) q :=
    (unit_smooth h).comp (f:=Prod.fst) q contDiffAt_fst
  have hr : ContDiffAt ℝ ∞ (fun w : Jet n => ‖w.1‖) q := contDiffAt_fst.norm ℝ h
  have hc : ContDiffAt ℝ ∞ (fun w : Jet n => sym n w.2.2.2.2) q :=
    contDiffAt_const.clm_apply contDiffAt_snd.snd.snd.snd
  refine (hx.prodMk (contDiffAt_snd.snd.fst.prodMk ?_)).prodMk
    (hr.smul contDiffAt_snd.snd.snd.fst)
  exact ((shape_smooth n).contDiffAt.comp q hx).clm_apply
    (contDiffAt_snd.snd.fst.prodMk (contDiffAt_const.prodMk ((hr.pow 2).smul hc)))

theorem domain_open (ho : IsOpen Ω) : IsOpen (domain Ω) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  exact inter_mem (continuous_fst.continuousAt.preimage_mem_nhds (eventually_ne_nhds hq.1))
    ((model_smooth hq.1).continuousAt.preimage_mem_nhds (ho.mem_nhds hq.2))

theorem eval_smooth (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω) :
    ContDiffOn ℝ ∞ (eval G) (domain Ω) := by
  intro q hq
  have hx : ContDiffAt ℝ ∞ (fun w : Jet n => unit w.1) q :=
    (unit_smooth hq.1).comp (f:=Prod.fst) q contDiffAt_fst
  have hc : ContDiffAt ℝ ∞ (fun w : Jet n => sym n w.2.2.2.2) q :=
    contDiffAt_const.clm_apply contDiffAt_snd.snd.snd.snd
  exact (((hg.contDiffAt (ho.mem_nhds hq.2)).comp q (model_smooth hq.1)).add
    ((hc.clm_apply hx).clm_apply hx)).contDiffWithinAt

theorem radii_affine (x : Ambient n) (z : ℝ) (A B : Mat n) (a b : ℝ) (hab : a+b=1) :
    radii x z (a • A + b • B) = a • radii x z A + b • radii x z B := by
  unfold radii
  rw [← map_smul (shapeL _),← map_smul (shapeL _),← map_add]
  apply congrArg
  simp only [map_add,map_smul,Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add]
  rw [← add_smul,hab,one_smul,smul_add,smul_comm _ a,smul_comm _ b]

theorem fiber (hc : Concave G Ω) (x : Ambient n) (t z : ℝ) (p : Ambient n)
    (A B : Mat n) (ha : (x,t,z,p,A) ∈ domain Ω) (hb : (x,t,z,p,B) ∈ domain Ω)
    (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    (x,t,z,p,(1-r) • A + r • B) ∈ domain Ω ∧
    (1-r) * operator G x t z p A + r * operator G x t z p B ≤
      operator G x t z p ((1-r) • A + r • B) := by
  have h := hc ⟨_,unit_mem (show x ≠ 0 from ha.1)⟩ z (‖x‖ • p)
  have h₁ := h.1 (x:=radii x z A) (y:=radii x z B) ha.2 hb.2
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
  have h₂ := h.2 (x:=radii x z A) (y:=radii x z B) ha.2 hb.2
    (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
  refine ⟨⟨ha.1,?_⟩,?_⟩
  · simp only [model,radii_affine _ _ _ _ (1-r) r (sub_add_cancel _ _)]
    exact h₁
  simp only [operator,model,radii_affine _ _ _ _ (1-r) r (sub_add_cancel _ _),
    map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  rw [mul_add,mul_add,add_add_add_comm]
  exact add_le_add_left h₂ _

end EK

end ParabolicCurvature.Analysis
