import ParabolicCurvature.CurvedMotion
import ParabolicCurvature.EvolutionCurvedDeSitterGeodesic

/-! # The three hyperquadric models

We compute the pullback of the ambient form on the polar cylinders.
The signatures of the last coordinate and the radial variable need
not agree.
-/

noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

namespace Polar

open InnerProductSpace

variable {m : CurvedLaw} {I : Set ℝ} {w : ℝ → Ambient n → ℝ}
    {R : RadialEquation F m} {x : Directions n} {v : ℝ}


open Real RoundSphere ParabolicCurvature.Evolution

def surface (θ β : ℝ → ℝ) (p : ℝ × Ambient n) :=
  θ p.1 • equator n p.2 + β p.1 • (pole n).val

variable {θ β : ℝ → ℝ} {μ r : ℝ}

theorem surface_smooth (n : ℕ) (hθ : ContDiff ℝ ∞ θ) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (surface (n:=n) θ β) :=
  ((hθ.comp contDiff_fst).smul ((equator n).toContinuousLinearMap.contDiff.comp
    contDiff_snd)).add ((hβ.comp contDiff_fst).smul contDiff_const)

theorem surface_derivative (hθ : ContDiff ℝ ∞ θ) (hβ : ContDiff ℝ ∞ β)
    (r c : ℝ) (x h : Ambient n) :
    fderiv ℝ (surface θ β) (r,x) (c,h) =
      equator n ((c * deriv θ r) • x + θ r • h) + (c * deriv β r) • (pole n).val := by
  let z := fun t : ℝ => (r + t*c,x + t • h)
  have he : z 0 = (r,x) := by simp [z]
  have hc : HasDerivAt (fun t : ℝ => r + t*c) c 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const c).const_add r)
  have hh : HasDerivAt (fun t : ℝ => x + t • h) h 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const h).const_add x)
  have hf := ((surface_smooth n hθ hβ).differentiable (by simp) (z 0)).hasFDerivAt.comp_hasDerivAt
    (f:=z) 0 (hc.prodMk hh)
  have hd := ((hθ.differentiable (by simp) _).hasDerivAt.comp 0 hc).smul
    ((equator n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hh)
  have hb := ((hβ.differentiable (by simp) _).hasDerivAt.comp 0 hc).smul_const (pole n).val
  have he' := hf.unique (hd.add hb)
  rw [he] at he'
  simpa [map_add,map_smul,add_comm,mul_comm] using he'

theorem surface_injective (hp : ∀ r ∈ Icc a b, 0 < θ r)
    (r) (hr : r ∈ Icc a b) (s) (hs : s ∈ Icc a b) (x y : Directions n)
    (he : surface θ β (r,x.val) = surface θ β (s,y.val)) : x = y := by
  have hb : β r = β s := by
    simpa [surface,inner_add_right,real_inner_smul_right,orthogonal] using
      congrArg (fun z => ⟪(pole n).val,z⟫) he
  simp only [surface,hb,add_left_inj] at he
  have hθ : θ r = θ s := by
    simpa [norm_smul,abs_of_pos (hp _ hr),abs_of_pos (hp _ hs)] using congrArg norm he
  rw [hθ] at he
  exact Subtype.ext ((equator n).injective (smul_right_injective _ (hp _ hs).ne' he))

theorem split_quad (μ c d : ℝ) (h k : Ambient n) :
    quad μ (equator n h + c • (pole n).val) (equator n k + d • (pole n).val) =
      ⟪h,k⟫ + μ * c * d := by
  have hh : ⟪equator n h,(pole n).val⟫ = 0 := by rw [real_inner_comm,orthogonal]
  simp [quad,axial,inner_add_left,inner_add_right,real_inner_smul_right,real_inner_smul_left,
    orthogonal,hh,LinearIsometry.inner_map_map]
  ring

def warped (n : ℕ) (m : CurvedLaw) (θ β : ℝ → ℝ) (μ a b : ℝ)
    (hθ : ContDiff ℝ ∞ θ) (hβ : ContDiff ℝ ∞ β)
    (hp : ∀ r ∈ Icc a b, 0 < θ r)
    (he : ∀ r : ℝ, deriv θ r ^ 2 + μ * deriv β r ^ 2 = m.σ) :
    Geometry n m a b where
  chart := surface θ β
  θ := θ
  metric := quad μ
  positive := hp
  smoothθ _ _ := hθ.contDiffAt
  smooth _ _ _ := (surface_smooth n hθ hβ).contDiffAt
  injective := surface_injective hp
  pull r _ x c d h hh k hk := by
    rw [surface_derivative hθ hβ,surface_derivative hθ hβ,split_quad]
    have h₁ := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hh
    have h₂ := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hk
    have h₃ : ⟪h,x.val⟫ = 0 := by rw [real_inner_comm,h₁]
    simp only [inner_add_left,inner_add_right,real_inner_smul_right,real_inner_smul_left,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,h₃,h₂]
    linear_combination c*d * he r

def spherical (n : ℕ) (ha : 0 < a) (hb : b < π / 2) : Geometry n .riemannian a b :=
  warped n .riemannian sin cos 1 a b contDiff_sin contDiff_cos
    (fun _ hr => sin_pos_of_pos_of_lt_pi (ha.trans_le hr.1)
      (hr.2.trans_lt (hb.trans (by linarith [Real.pi_pos]))))
    (fun r => by simp [Real.deriv_sin,Real.deriv_cos,CurvedLaw.σ])

def hyperbolic (n : ℕ) (ha : 0 < a) (b : ℝ) : Geometry n .riemannian a b :=
  warped n .riemannian sinh cosh (-1) a b contDiff_sinh contDiff_cosh
    (fun _ hr => sinh_pos_iff.mpr (ha.trans_le hr.1))
    (fun r => by rw [Real.deriv_sinh,Real.deriv_cosh,neg_one_mul,← sub_eq_add_neg]
                 exact cosh_sq_sub_sinh_sq r)

def lorentzian (n : ℕ) (m : CurvedLaw) (hm : m.σ = -1) (a b : ℝ) :
    Geometry n m a b :=
  warped n m cosh sinh (-1) a b contDiff_cosh contDiff_sinh (fun r _ => cosh_pos r)
    (fun r => by rw [Real.deriv_cosh,Real.deriv_sinh,hm]
                 linarith only [cosh_sq_sub_sinh_sq r])

def deSitter (n : ℕ) (a b : ℝ) : Geometry n .deSitter a b :=
  lorentzian n .deSitter rfl a b

def deSitterPower (n : ℕ) (a b : ℝ) : Geometry n .deSitterPower a b :=
  lorentzian n .deSitterPower rfl a b

theorem spherical_point (ha : 0 < a) (hb : b < π/2) (r : ℝ) (x : Ambient n) :
    (spherical n ha hb).chart (r,x) = RoundSphere.point r x := rfl

theorem hyperbolic_point (ha : 0 < a) (b r : ℝ) (x : Ambient n) :
    (hyperbolic n ha b).chart (r,x) = HyperbolicMotion.point r x := rfl

theorem lorentzian_point (hm : m.σ = -1) (a b r : ℝ) (x : Ambient n) :
    (lorentzian n m hm a b).chart (r,x) = HyperbolicMotion.normal r x := rfl

end Polar

end ParabolicCurvature.Analysis
