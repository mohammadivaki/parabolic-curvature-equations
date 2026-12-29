import ParabolicCurvature.EvolutionCurvedDeSitterGeodesic

/-! # The hypotheses of Theorem 3.2 in de Sitter space -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

open Real Evolution DeSitterMotion
open HyperbolicMotion (point normal)
variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ}

abbrev DeSitterDatum (n : ℕ) := Args (Ambient (n+1)) → ℝ

/-- Only the spacelike unit vectors are needed in (3.1). At the lower
and upper barriers the signs are reversed because σ = −1. -/
structure DeSitterData (F : (Fin n → ℝ) → ℝ) (f : DeSitterDatum n) (a b : ℝ) : Prop where
  inner : 0 < a
  order : a < b
  positive : ∀ s : ℝ, 0 < s → ∀ x ∈ annulus n a b,
    ∀ ν : Ambient (n+1), quad (-1) ν ν = -1 → 0 < axial ν → 0 < f (s,x,ν)
  smooth : ∀ s : ℝ, 0 < s → ∀ x ∈ annulus n a b,
    ∀ ν : Ambient (n+1), quad (-1) ν ν = -1 → 0 < axial ν → ContDiffAt ℝ ∞ f (s,x,ν)
  hessian : ∀ s : ℝ, 0 < s → ∀ x ∈ annulus n a b,
    ∀ ν : Ambient (n+1), quad (-1) ν ν = -1 → 0 < axial ν →
    ∀ v : Ambient (n+1), quad (-1) v v = 1 → quad (-1) v x = 0 →
    deriv (deriv (fun t => -(f (s,geodesic x v t,ν))⁻¹)) 0 - (f (s,x,ν))⁻¹ < 0
  lower : ∀ u : Directions n,
    f (cosh a,normal a u.val,point a u.val) ≤ F (fun _ => tanh a)
  upper : ∀ u : Directions n,
    F (fun _ => tanh b) ≤ f (cosh b,normal b u.val,point b u.val)

end ParabolicCurvature

namespace ParabolicCurvature.Evolution

open Real
variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ} {f : DeSitterDatum n}

namespace DeSitterMotion
open HyperbolicMotion (project project_eq project_smul project_smooth)
variable (h : DeSitterData F f a b)
include h

theorem regular {p : Args (Ambient (n+1))} (hp : p ∈ arguments n a b) :
    ContDiffAt ℝ ∞ (prescribed f) p ∧ prescribed f p < 0 := by
  have hs : 0 < p.1 := one_pos.trans_le hp.1.1
  have hx : p.2.1 ∈ annulus n a b := hp.2.1
  have hv : quad (-1) p.2.2 p.2.2 = -1 := hp.2.2.1
  have hn : 0 < axial p.2.2 := (cosh_pos 0).trans_le hp.2.2.2.1
  have hx' : 1 * quad (-1) p.2.1 p.2.1 = 1 := by rw [one_mul,hx.1]
  have hv' : -1 * quad (-1) p.2.2 p.2.2 = 1 := by rw [hv]; norm_num
  have he : (p.1,project 1 p.2.1,project (-1) p.2.2) = p := by
    simp [project_eq hx',project_eq hv']
  have hd : ContDiffAt ℝ ∞ f (p.1,project 1 p.2.1,project (-1) p.2.2) := by
    rw [he]; exact h.smooth _ hs _ hx _ hv hn
  have hpos : 0 < f (p.1,project 1 p.2.1,project (-1) p.2.2) := by
    rw [he]; exact h.positive _ hs _ hx _ hv hn
  have hcomp : ContDiffAt ℝ ∞ (fun q : Args (Ambient (n+1)) =>
      f (q.1,project 1 q.2.1,project (-1) q.2.2)) p :=
    hd.comp (f:=fun q => (q.1,project 1 q.2.1,project (-1) q.2.2)) p
    (contDiffAt_fst.prodMk (((project_smooth hx').comp p (contDiffAt_fst.comp p contDiffAt_snd)).prodMk
      ((project_smooth hv').comp p (contDiffAt_snd.comp p contDiffAt_snd))))
  exact ⟨(hcomp.inv hpos.ne').neg,neg_neg_of_pos (inv_pos.mpr hpos)⟩

theorem hessian (p : Evaluation n) (hp : p ∈ evaluations n a b) :
    spatial (prescribed f) p < 0 := by
  let s := p.1.1
  let x := p.1.2.1
  let ν := p.1.2.2
  let v := p.2
  have hs : 0 < s := one_pos.trans_le hp.1.1.1
  have hx : x ∈ annulus n a b := hp.1.2.1
  have hn : quad (-1) ν ν = -1 := hp.1.2.2.1
  have hv : quad (-1) v v = 1 := hp.2.1.1
  have ho : quad (-1) v x = 0 := hp.2.2
  let g (y : Ambient (n+1)) := prescribed f (s,y,ν)
  have hc := (regular h hp.1).1
  have hd : ContDiffAt ℝ ∞ g x := hc.comp (f:=fun y => (s,y,ν)) _ (by fun_prop)
  have hz : fderiv ℝ g x x = 0 := by
    have hx' : 1 * quad (-1) x x = 1 := by rw [one_mul,hx.1]
    have hu := (hasDerivAt_id' (1:ℝ)).smul_const x
    rw [one_smul] at hu
    have ht := (diff hd).hasFDerivAt.comp_hasDerivAt_of_eq 1 hu (one_smul _ _).symm
    apply ht.unique ((hasDerivAt_const _ (g x)).congr_of_eventuallyEq _)
    filter_upwards [eventually_gt_nhds one_pos] with t ht'
    simp only [Function.comp_apply,g,prescribed,project_smul hx' ht',project_eq hx']
  have hh := geodesic_hessian hd hz v
  have he : (fun t => g (geodesic x v t)) =
      fun t => -(f (s,geodesic x v t,ν))⁻¹ :=
    funext fun t => prescribed_eq s (geodesic_unit hx.1 hv ho t) hn
  rw [he] at hh
  have ht := h.hessian _ hs _ hx _ hn ((cosh_pos 0).trans_le hp.1.2.2.2.1) _ hv ho
  rw [hh] at ht
  rw [spatial,slice_hessian hc]
  change prescribed f (s,x,ν) + fderiv ℝ (fderiv ℝ g) x v v < 0
  rw [prescribed_eq _ hx.1 hn]
  linarith only [ht]

theorem data : Data a b (prescribed f) :=
  ⟨fun _ hp => (regular h hp).1,fun _ hp => (regular h hp).2,hessian h⟩


end DeSitterMotion

end ParabolicCurvature.Evolution
