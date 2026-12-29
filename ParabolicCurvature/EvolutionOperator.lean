import ParabolicCurvature.EvolutionRadial

/-! # The linearized operator and the chain rule for curvature functions -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- Euler's identity from homogeneity along the ray through the point. -/
theorem euler {f : U → ℝ} {a : U} (hf : DifferentiableAt ℝ f a)
    (hh : ∀ᶠ t in 𝓝 (1:ℝ), f (t • a) = t * f a) : D a f a = f a := by
  have hd := (hasDerivAt_id' (1:ℝ)).smul_const a
  rw [one_smul] at hd
  have ht := hf.hasFDerivAt.comp_hasDerivAt_of_eq 1 hd (one_smul _ _).symm
  have hm := (hasDerivAt_id' (1:ℝ)).mul_const (f a)
  exact (ht.unique (hm.congr_of_eventuallyEq hh)).trans (one_mul _)

/-- The linearization in a principal frame has weights wᵢ = Fⁱⁱ. -/
structure Curvature (c : Chart n U V) where
  F : Mat n → ℝ
  Φ : ℝ → ℝ
  w : Fin n → ℝ
  smooth : ContDiffAt ℝ ∞ F (field c.A c.z)
  outer : ContDiffAt ℝ ∞ Φ (F (field c.A c.z))
  homogeneous : ∀ᶠ t in 𝓝 (1:ℝ), F (t • field c.A c.z) = t * F (field c.A c.z)
  diagonal : ∀ Y : Mat n, D Y F (field c.A c.z) = ∑ i, w i * Y i i

variable {c : Chart n U V}

namespace Curvature
variable (f : Curvature c)

def value := f.F ∘ field c.A
def speed := f.Φ ∘ f.value
def prime := D (1:ℝ) f.Φ (f.value c.z)
def second := fderiv ℝ (fderiv ℝ f.Φ) (f.value c.z) 1 1
def tr := ∑ i, f.w i
def square := ∑ i, f.w i * c.κ i ^ 2

def L (r : U → ℝ) :=
  D c.t r c.z - f.prime * ∑ k, f.w k * D (c.e k) (D (c.e k) r) c.z

def tensorL (M : MatrixField U n) (r : Fin n → ℝ) (i j : Fin n) :=
  D c.t (M i j) c.z - f.prime * ∑ k, f.w k * c.covDD M r i j k

theorem tensorL_eq (h : c.Frame) (M : MatrixField U n) (r : Fin n → ℝ) (i j : Fin n) :
    f.tensorL M r i j = f.L (M i j) := by
  simp only [tensorL,h.covDD_eq,L]

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem homogeneous_trace : ∑ i, f.w i * c.A i i c.z = f.value c.z :=
  (f.diagonal (field c.A c.z)).symm.trans (euler (diff f.smooth) f.homogeneous)

theorem trace_eq (h : c.Frame) : ∑ i, f.w i * c.κ i = f.value c.z := by
  simpa only [h.principal, Chart.δ,ite_true, one_mul] using f.homogeneous_trace

theorem value_reg (h : c.Frame) : ContDiffAt ℝ ∞ f.value c.z :=
  f.smooth.comp _ (reg_field h.Areg)

theorem speed_reg (h : c.Frame) : ContDiffAt ℝ ∞ f.speed c.z :=
  f.outer.comp (f:=f.value) c.z (f.value_reg h)

theorem value_D (h : c.Frame) (v : U) :
    D v f.value c.z = ∑ i, f.w i * D v (c.A i i) c.z := by
  unfold value
  rw [D_comp _ (diff f.smooth) (diff (reg_field h.Areg)),f.diagonal]
  simp only [field_D _ h.Areg]

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem scalar (m : ℝ) : D m f.Φ (f.value c.z) = f.prime * m := by
  change (fderiv ℝ f.Φ (f.value c.z)) m = fderiv ℝ f.Φ (f.value c.z) 1 * m
  rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem speed_D (h : c.Frame) (v : U) :
    D v f.speed c.z = f.prime * ∑ i, f.w i * D v (c.A i i) c.z := by
  unfold speed
  rw [D_comp (f:=f.value) _ (diff f.outer) (diff (f.value_reg h)),f.scalar,f.value_D h]

/-- The two quadratic terms involving the Hessian of F and Φ″. -/
def quadratic (i j : Fin n) :=
  f.prime * fderiv ℝ (fderiv ℝ f.F) (field c.A c.z)
    (D (c.e j) (field c.A) c.z) (D (c.e i) (field c.A) c.z) +
  f.second * D (c.e i) f.value c.z * D (c.e j) f.value c.z

theorem speed_DD (h : c.Frame) (i j : Fin n) :
    D (c.e j) (D (c.e i) f.speed) c.z =
      f.prime * (∑ k, f.w k * D (c.e j) (D (c.e i) (c.A k k)) c.z) + f.quadratic i j := by
  have hv : D (c.e j) (D (c.e i) f.value) c.z =
      (∑ k, f.w k * D (c.e j) (D (c.e i) (c.A k k)) c.z) +
      fderiv ℝ (fderiv ℝ f.F) (field c.A c.z)
        (D (c.e j) (field c.A) c.z) (D (c.e i) (field c.A) c.z) := by
    unfold value
    rw [DD_comp _ _ f.smooth (reg_field h.Areg),f.diagonal]
    simp only [field_DD _ _ h.Areg]
  have hs (x y : ℝ) : fderiv ℝ (fderiv ℝ f.Φ) (f.value c.z) x y = f.second * y * x := by
    let B := fderiv ℝ (fderiv ℝ f.Φ) (f.value c.z)
    have hh : B (x • (1:ℝ)) (y • (1:ℝ)) = x * (y * B 1 1) := by
      rw [map_smul B,app_smul,map_smul,smul_eq_mul]
    simp only [smul_eq_mul,mul_one] at hh
    change B x y = B 1 1 * y * x
    rw [hh]
    ring
  unfold speed
  rw [DD_comp (f:=f.value) _ _ f.outer (f.value_reg h),f.scalar,hv,hs,quadratic]
  ring

end Curvature

end ParabolicCurvature.Evolution
