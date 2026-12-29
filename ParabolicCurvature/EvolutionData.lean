import ParabolicCurvature.EvolutionOperator
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The prescribed function and its derivatives in the three arguments -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial}

abbrev Args (V : Type) := ℝ × V × V

def args (r : c.Radial) (y : U) : Args V := (r.s y,c.X y,c.N y)

/-- The zero-homogeneous extensions in the two ambient variables of Section 4.
No homogeneity in x is required for Euclidean space. -/
structure Datum (r : c.Radial) where
  φ : Args V → ℝ
  smooth : ContDiffAt ℝ ∞ φ (args r c.z)
  degreeX : c.K ≠ 0 → ∀ᶠ t in 𝓝 (1:ℝ),
    φ (r.s c.z,t • c.X c.z,c.N c.z) = φ (args r c.z)
  degreeN : ∀ᶠ t in 𝓝 (1:ℝ),
    φ (r.s c.z,c.X c.z,t • c.N c.z) = φ (args r c.z)

theorem D_prod {f : U → V} {g : U → ℝ} {a : U} (v : U)
    (hg : DifferentiableAt ℝ g a) (hf : DifferentiableAt ℝ f a)
    {k : U → V} (hk : DifferentiableAt ℝ k a) :
    D v (fun y => (g y,f y,k y)) a = (D v g a,D v f a,D v k a) := by
  have he := hg.hasFDerivAt.prodMk (hf.hasFDerivAt.prodMk hk.hasFDerivAt)
  rw [D,he.fderiv]
  rfl

theorem reg_args (h : c.Frame) : ContDiffAt ℝ ∞ (args r) c.z :=
  (r.s_reg h).prodMk (h.Xreg.prodMk h.Nreg)

theorem D_args (h : c.Frame) (v : U) :
    D v (args r) c.z = (D v r.s c.z,D v c.X c.z,D v c.N c.z) :=
  D_prod _ (diff (r.s_reg h)) (diff h.Xreg) (diff h.Nreg)

theorem DD_args (h : c.Frame) (u v : U) :
    D u (D v (args r)) c.z = (D u (D v r.s) c.z,D u (D v c.X) c.z,D u (D v c.N) c.z) := by
  have he : D v (args r) =ᶠ[𝓝 c.z] fun y => (D v r.s y,D v c.X y,D v c.N y) := by
    filter_upwards [nearby (r.s_reg h),nearby h.Xreg,nearby h.Nreg] with y hs hx hn
    exact D_prod _ hs hx hn
  rw [D_congr _ he]
  exact D_prod _ (diff (regD (r.s_reg h) _)) (diff (regD h.Xreg _)) (diff (regD h.Nreg _))

namespace Datum
variable (d : Datum r)
def value := d.φ ∘ args r
def ds := D (1,0,0) d.φ (args r c.z)
def dx := (fderiv ℝ d.φ (args r c.z)).comp
  ((ContinuousLinearMap.inr ℝ ℝ (V × V)).comp (ContinuousLinearMap.inl ℝ V V))
def dn := (fderiv ℝ d.φ (args r c.z)).comp
  ((ContinuousLinearMap.inr ℝ ℝ (V × V)).comp (ContinuousLinearMap.inr ℝ V V))

theorem reg (h : c.Frame) : ContDiffAt ℝ ∞ d.value c.z := d.smooth.comp _ (reg_args h)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem splitD (s : ℝ) (x y : V) :
    D (s,x,y) d.φ (args r c.z) = d.ds * s + d.dx x + d.dn y := by
  have he : (s,x,y) = s • ((1,0,0):Args V) + (0,x,0) + (0,0,y) := by
    ext <;> simp
  rw [he,D,map_add,map_add,map_smul,smul_eq_mul,mul_comm]
  rfl

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem radialX : c.K * d.dx (c.X c.z) = 0 := by
  by_cases hk : c.K = 0
  · rw [hk,zero_mul]
  have hd := (hasDerivAt_const (1:ℝ) (r.s c.z)).prodMk
    (((hasDerivAt_id' (1:ℝ)).smul_const (c.X c.z)).prodMk (hasDerivAt_const (1:ℝ) (c.N c.z)))
  have he := (diff d.smooth).hasFDerivAt.comp_hasDerivAt_of_eq 1 hd (by simp [args])
  have ht := he.unique ((hasDerivAt_const (1:ℝ) (d.φ (args r c.z))).congr_of_eventuallyEq
    (d.degreeX hk))
  rw [one_smul] at ht
  exact mul_eq_zero_of_right _ ht

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem radialN : d.dn (c.N c.z) = 0 := by
  have hd := (hasDerivAt_const (1:ℝ) (r.s c.z)).prodMk
    ((hasDerivAt_const (1:ℝ) (c.X c.z)).prodMk ((hasDerivAt_id' (1:ℝ)).smul_const (c.N c.z)))
  have he := (diff d.smooth).hasFDerivAt.comp_hasDerivAt_of_eq 1 hd (by simp [args])
  have ht := he.unique ((hasDerivAt_const (1:ℝ) (d.φ (args r c.z))).congr_of_eventuallyEq
    d.degreeN)
  rw [one_smul] at ht
  exact ht

/-- Differential of φ in the two tangential directions that occur in the drift. -/
def drift (i : Fin n) := d.ds * r.rho i + d.dn (c.E i)

def orderZero := c.σ * d.dx (c.N c.z) + c.σ * d.ds * r.theta c.z - c.K * d.dn (c.X c.z)

theorem time {u : U → ℝ} (h : c.Motion u) :
    D c.t d.value c.z =
      d.orderZero * u c.z - ∑ i, D (c.e i) u c.z * d.drift i := by
  unfold value
  rw [D_comp _ (diff d.smooth) (diff (reg_args h.toFrame)),D_args h.toFrame,d.splitD,
    h.velocity,h.normal_velocity,r.support_time h]
  simp only [map_add,map_smul,map_sum,smul_eq_mul,neg_mul,Finset.sum_neg_distrib,
    drift,orderZero,mul_add,mul_sub,Finset.sum_add_distrib,Finset.mul_sum]
  have he : ∑ i, d.ds * (D (c.e i) u c.z * r.rho i) =
      ∑ i, D (c.e i) u c.z * (d.ds * r.rho i) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  ring

end Datum

end ParabolicCurvature.Evolution
