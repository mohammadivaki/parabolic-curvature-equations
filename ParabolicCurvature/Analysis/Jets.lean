module

public import ChristoffelMinkowski.ShortInitial
public import ChristoffelMinkowski.ShortCutoff
public import ChristoffelMinkowski.ShortPerturbation

/-! # The value, spherical gradient and matrix of radii of a scalar function -/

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

abbrev Point (n : ℕ) := State n × Ambient n
abbrev Jets (n : ℕ) (α : ℝ≥0) (T : ℝ) := Field n α T (Point n)
abbrev Response (n : ℕ) (α : ℝ≥0) (T : ℝ) := Round n α T →L[ℝ] Jets n α T
abbrev Lower (n : ℕ) := ℝ × Dual n
abbrev Coeff (n : ℕ) := Lower n →L[ℝ] ℝ

def slope (f : Ambient n → ℝ) (x : Ambient n) :=
  projection x (raiseL n (fderiv ℝ f x))

def data (f : Ambient n → ℝ) (x : Ambient n) : Point n :=
  (state f x, slope f x)

def lower (f : Ambient n → ℝ) (x : Ambient n) : Lower n := (f x,fderiv ℝ f x)

def lift (x : Ambient n) : Derivatives n →L[ℝ] Point n :=
  (embed x).prod (((projection x).comp (raiseL n)).comp
    ((ContinuousLinearMap.fst ℝ (Dual n) (Bilinear n)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Dual n × Bilinear n))))

def delta (f : Ambient n → ℝ) (x : Ambient n) := lift x (jet f x)

theorem projection_cd (n : ℕ) : ContDiff ℝ ∞ (projection (n := n)) := by
  apply contDiff_clm_apply_iff.mpr
  intro w
  simp only [projection_apply,Newton.project]
  exact contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)

theorem lift_cd (n : ℕ) : ContDiff ℝ ∞ (lift (n := n)) := by
  apply contDiff_clm_apply_iff.mpr
  intro d
  exact ((embed_smooth n).clm_apply contDiff_const).prodMk
    ((projection_cd n).clm_apply contDiff_const)

theorem delta_cd {s : Ambient n → ℝ} (h : Newton.Smooth s) (x : Directions n) :
    ContDiffAt ℝ ∞ (delta s) x.val :=
  (lift_cd n).contDiffAt.clm_apply (jet_smooth h x)

theorem data_cd {s : Ambient n → ℝ} (h : Newton.Smooth s) (x : Directions n) :
    ContDiffAt ℝ ∞ (data s) x.val :=
  (state_smooth h x).prodMk (delta_cd h x).snd

variable {f g : Ambient n → ℝ} {x : Ambient n}

theorem delta_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    delta (fun y => f y + g y) x = delta f x + delta g x := by
  rw [delta,jet_add hf hg,map_add]
  rfl

theorem delta_smul (hf : ContDiffAt ℝ 2 f x) (c : ℝ) :
    delta (fun y => c * f y) x = c • delta f x := by
  rw [delta,jet_smul hf,map_smul]
  rfl

theorem data_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    data (fun y => f y + g y) x = data f x + delta g x :=
by
  have hh := congrArg Prod.snd (delta_add hf hg)
  exact Prod.ext (state_add hf hg) hh

end ParabolicCurvature.Analysis
