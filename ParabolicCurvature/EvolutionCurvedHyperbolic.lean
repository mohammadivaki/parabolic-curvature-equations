import ParabolicCurvature.EvolutionCurvedHyperboloid
import ParabolicCurvature.EvolutionCurvedSphere

/-! # The estimates on a hyperbolic annulus -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

open Real Evolution HyperbolicMotion
variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ}

abbrev HyperbolicDatum (n : ℕ) := Args (Ambient (n+1)) → ℝ

/-- The second derivative in (3.1) is measured on the unit speed
hyperbolic geodesic, with the other arguments held fixed. -/
structure HyperbolicData (F : (Fin n → ℝ) → ℝ) (f : HyperbolicDatum n) (a b : ℝ) : Prop where
  inner : 0 < a
  order : a < b
  positive : ∀ s : ℝ, 0 < s → ∀ x ∈ annulus n a b,
    ∀ ν : Ambient (n+1), quad (-1) ν ν = 1 → 0 < f (s,x,ν)
  smooth : ∀ s : ℝ, 0 < s → ∀ x ∈ annulus n a b,
    ∀ ν : Ambient (n+1), quad (-1) ν ν = 1 → ContDiffAt ℝ ∞ f (s,x,ν)
  hessian : ∀ s : ℝ, 0 < s → ∀ x ∈ annulus n a b,
    ∀ ν : Ambient (n+1), quad (-1) ν ν = 1 →
    ∀ v : Ambient (n+1), quad (-1) v v = 1 → quad (-1) v x = 0 →
    deriv (deriv (fun t => -(f (s,geodesic x v t,ν))⁻¹)) 0 + (f (s,x,ν))⁻¹ < 0
  lower : ∀ u : Directions n,
    F (fun _ => cosh a / sinh a) ≤ f (sinh a,point a u.val,normal a u.val)
  upper : ∀ u : Directions n,
    f (sinh b,point b u.val,normal b u.val) ≤ F (fun _ => cosh b / sinh b)

end ParabolicCurvature

namespace ParabolicCurvature.Evolution

open Real
variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ} {f : HyperbolicDatum n}

namespace HyperbolicMotion

variable (h : HyperbolicData F f a b)

def region : Zone n where
  K := -1
  sign := Or.inr rfl
  region := annulus n a b
  compact := compact n a b
  m := sinh a
  H := sinh b
  l := cosh a
  L := cosh b
  positive := sinh_pos_iff.mpr h.inner
  outer := sinh_pos_iff.mpr (h.inner.trans h.order)
  north := cosh_pos a
  top := cosh_pos b
  base := fun _ hx => hx.1
  height := fun _ hx => hx.2
  radial := by
    intro x hx
    have hl := pow_le_pow_left₀ (cosh_pos a).le hx.2.1 2
    have hu := pow_le_pow_left₀ ((cosh_pos a).le.trans hx.2.1) hx.2.2 2
    constructor <;> linarith only [hl,hu,cosh_sq_sub_sinh_sq a,cosh_sq_sub_sinh_sq b]

theorem regular {p : Args (Ambient (n+1))} (hp : p ∈ (region h).arguments) :
    ContDiffAt ℝ ∞ (prescribed f) p ∧ prescribed f p < 0 := by
  have hs : 0 < p.1 := (region h).positive.trans_le hp.1.1
  have hx : p.2.1 ∈ annulus n a b := hp.2.1
  have hv : quad (-1) p.2.2 p.2.2 = 1 := hp.2.2.1
  have hx' : -1 * quad (-1) p.2.1 p.2.1 = 1 := by rw [hx.1]; norm_num
  have hv' : 1 * quad (-1) p.2.2 p.2.2 = 1 := by rw [one_mul,hv]
  have he : (p.1,project (-1) p.2.1,project 1 p.2.2) = p := by
    simp [project_eq hx',project_eq hv']
  have hd : ContDiffAt ℝ ∞ f (p.1,project (-1) p.2.1,project 1 p.2.2) := by
    rw [he]; exact h.smooth _ hs _ hx _ hv
  have hpos : 0 < f (p.1,project (-1) p.2.1,project 1 p.2.2) := by
    rw [he]; exact h.positive _ hs _ hx _ hv
  have hcomp : ContDiffAt ℝ ∞ (fun q : Args (Ambient (n+1)) =>
      f (q.1,project (-1) q.2.1,project 1 q.2.2)) p :=
    hd.comp (f:=fun q => (q.1,project (-1) q.2.1,project 1 q.2.2)) p
    (contDiffAt_fst.prodMk (((project_smooth hx').comp p (contDiffAt_fst.comp p contDiffAt_snd)).prodMk
      ((project_smooth hv').comp p (contDiffAt_snd.comp p contDiffAt_snd))))
  exact ⟨(hcomp.inv hpos.ne').neg,neg_neg_of_pos (inv_pos.mpr hpos)⟩

theorem hessian (p : Zone.Evaluation n) (hp : p ∈ (region h).evaluations) :
    (region h).spatial (prescribed f) p < 0 := by
  let s := p.1.1
  let x := p.1.2.1
  let ν := p.1.2.2
  let v := p.2
  have hs : 0 < s := (region h).positive.trans_le hp.1.1.1
  have hx : x ∈ annulus n a b := hp.1.2.1
  have hn : quad (-1) ν ν = 1 := hp.1.2.2.1
  have hv : quad (-1) v v = 1 := hp.2.1.1
  have ho : quad (-1) v x = 0 := hp.2.2
  let g (y : Ambient (n+1)) := prescribed f (s,y,ν)
  have hc := (regular h hp.1).1
  have hd : ContDiffAt ℝ ∞ g x := hc.comp (f:=fun y => (s,y,ν)) _ (by fun_prop)
  have hz : fderiv ℝ g x x = 0 := by
    have hx' : -1 * quad (-1) x x = 1 := by rw [hx.1]; norm_num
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
  have ht := h.hessian _ hs _ hx _ hn _ hv ho
  rw [hh] at ht
  rw [Zone.spatial,slice_hessian hc,show (region h).K = -1 from rfl]
  change -1 * prescribed f (s,x,ν) + fderiv ℝ (fderiv ℝ g) x v v < 0
  rw [prescribed_eq _ hx.1 hn]
  linarith only [ht]

theorem data : (region h).Data (prescribed f) :=
  ⟨fun _ hp => (regular h hp).1,fun _ hp => (regular h hp).2,hessian h⟩

def initial (h₁ : Assumption31i F) : InnerSlice F (region h) (prescribed f) where
  point := point a
  normal := normal a
  curvature := cosh a / sinh a
  positive := div_pos (region h).north (region h).positive
  radial := fun _ => radial_eq _ _
  lower := by
    intro u
    rw [prescribed_eq _ (point_unit _ _) (normal_unit _ _),neg_le_neg_iff]
    exact inv_anti₀ (h₁.positive _ (fun _ => div_pos (region h).north (region h).positive)) (h.lower u)

end HyperbolicMotion

open HyperbolicMotion

theorem Slab.round_estimate_3_2_hyperbolic (h₁ : Assumption31i F) (h₂ : Assumption31ii F)
    (hp : HyperbolicData F f a b) :
    ∃ ℓ L : ℝ, 0 < ℓ ∧ 0 < L ∧
      ∀ {W D : Type} [TopologicalSpace W] [CompactSpace W]
      [NormedAddCommGroup D] [NormedSpace ℝ D] (T : Slab W D (Ambient (n+1)) F),
      T.Curved (region hp) (prescribed f) → Slab.Timed T → T.Starts (HyperbolicMotion.initial hp h₁) →
      ∀ x i, ℓ ≤ T.κ x i ∧ T.κ x i ≤ L :=
  Slab.round_estimate_3_2_curved h₁ h₂ (by change (-1 : ℝ) = 1 → _; norm_num)
    (data hp) (HyperbolicMotion.initial hp h₁)

end ParabolicCurvature.Evolution
