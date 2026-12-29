import ParabolicCurvature.EvolutionPositive
import ParabolicCurvature.PowerHessian

/-! # The prescribed power of the support in Sections 5.2 and 5.3 -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

variable {q : ℝ} {φ : V → ℝ}

/-- The factor φ may include the positive constant in Theorem 3.16. -/
structure Power (d : Datum r) (q : ℝ) (φ : V → ℝ) : Prop where
  formula : ∀ Z : Args V, d.φ Z = Z.1 ^ (1-q) * φ Z.2.2
  positive : 0 < φ (c.N c.z)
  support : 0 < r.s c.z
  regular : ContDiffAt ℝ ∞ φ (c.N c.z)

private theorem deriv_line {g : U → ℝ} {x : U} (v : U) (t : ℝ)
    (hg : DifferentiableAt ℝ g (x + t • v)) :
    HasDerivAt (fun y : ℝ => g (x + y • v)) (D v g (x + t • v)) t := by
  have hh := ((hasDerivAt_id' t).smul_const v).const_add x
  rw [one_smul] at hh
  exact hg.hasFDerivAt.comp_hasDerivAt_of_eq _ hh rfl

theorem deriv_line_zero {g : U → ℝ} {x : U} (v : U) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun y : ℝ => g (x + y • v)) (D v g x) 0 := by
  simpa only [zero_smul,add_zero] using deriv_line (x:=x) (g:=g) v 0 (by simpa)

theorem second_line_zero {g : U → ℝ} {x : U} (v : U) (hg : ContDiffAt ℝ ∞ g x) :
    deriv (deriv (fun y : ℝ => g (x + y • v))) 0 = fderiv ℝ (fderiv ℝ g) x v v := by
  have ht : Tendsto (fun y : ℝ => x + y • v) (𝓝 0) (𝓝 x) := by
    have h : ContinuousAt (fun y : ℝ => x + y • v) 0 := by fun_prop
    simpa only [zero_smul,add_zero] using h.tendsto
  have he : deriv (fun y : ℝ => g (x + y • v)) =ᶠ[𝓝 0] fun y : ℝ => D v g (x + y • v) := by
    filter_upwards [ht.eventually (nearby hg)] with t h
    exact (deriv_line v t h).deriv
  rw [he.deriv_eq,(deriv_line_zero v (diff (regD hg v))).deriv,DD (hg.of_le (by simp))]

namespace Power
open Datum
variable (h : Power d q φ)
include h

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem value : d.value c.z = r.s c.z ^ (1-q) * φ (c.N c.z) := h.formula (args r c.z)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem value_pos : 0 < d.value c.z :=
  h.value.symm ▸ mul_pos (Real.rpow_pos_of_pos h.support _) h.positive

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
private theorem Dx {x : Args V} (v : V) (hs : DifferentiableAt ℝ d.φ x) :
    D (0,v,0) d.φ x = 0 := by
  have hd := deriv_line_zero (0,v,0) hs
  have he : (fun y : ℝ => d.φ (x + y • (0,v,0))) = fun _ => d.φ x := by
    funext y
    simp [h.formula]
  rw [he] at hd
  exact hd.unique (hasDerivAt_const _ _)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem dx_zero (v : V) : d.dx v = 0 := h.Dx _ (diff d.smooth)

theorem hx (i : Fin n) (Z : Args V) : d.H Z (xDir c i) = 0 := by
  have he : D (xDir c i) d.φ =ᶠ[𝓝 (args r c.z)] fun _ => 0 :=
    (nearby d.smooth).mono fun _ hs => h.Dx _ hs
  rw [H,← DD (d.smooth.of_le (by simp)),D_congr _ he,D_const]

theorem xx_zero (i : Fin n) : d.xx i = 0 := h.hx i _

theorem linear_eq (i : Fin n) :
    d.linearPart i = c.σ * d.ds * r.theta c.z - c.K * d.dn (c.X c.z) := by
  have hh : d.H (xDir c i) (yDir r i) = d.H (yDir r i) (xDir c i) :=
    (d.smooth.isSymmSndFDerivAt (by simp)).eq _ _
  rw [linearPart,hh,h.hx,h.dx_zero]
  ring

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem support_partial : d.ds * r.s c.z = (1-q) * d.value c.z := by
  have hd := deriv_line_zero ((1,0,0):Args V) (diff d.smooth)
  have he : (fun y : ℝ => d.φ (args r c.z + y • (1,0,0))) =
      fun y => (r.s c.z + y) ^ (1-q) * φ (c.N c.z) := by
    funext y
    simp [h.formula,args]
  rw [he] at hd
  have ht : HasDerivAt (fun y : ℝ => r.s c.z + y) 1 0 :=
    (hasDerivAt_id' (0:ℝ)).const_add _
  have hs := h.support
  have ht' := (rpow_D ht (by simpa using hs) (1-q)).mul_const (φ (c.N c.z))
  have hh : d.ds = _ := hd.unique ht'
  simp only [add_zero] at hh
  rw [hh,h.value]
  field_simp

theorem yy_eq (i : Fin n) :
    d.yy i = deriv (deriv (fun t : ℝ => (r.s c.z + t * r.rho i) ^ (1-q) *
      φ (c.N c.z + t • c.E i))) 0 := by
  have he : (fun y : ℝ => d.φ (args r c.z + y • yDir r i)) =
      fun y => (r.s c.z + y * r.rho i) ^ (1-q) * φ (c.N c.z + y • c.E i) := by
    funext y
    simp [h.formula,args,yDir]
  rw [← he,second_line_zero _ d.smooth]
  rfl

/-- The factor multiplying −q f is the normal Hessian of φ^(1/q)
divided by φ^(1/q), evaluated on a unit principal direction. -/
def ratio (c : Chart n U V) (q : ℝ) (φ : V → ℝ) (i : Fin n) :=
  deriv (deriv (fun t : ℝ => φ (c.N c.z + t • c.E i) ^ (1/q))) 0 /
    φ (c.N c.z) ^ (1/q)

theorem estimate (hq : 0 < q * (q-1)) (i : Fin n) :
    -d.yy i ≤ -q * d.value c.z * ratio c q φ i := by
  let g (t : ℝ) := φ (c.N c.z + t • c.E i)
  have hg : g 0 = φ (c.N c.z) := by simp [g]
  have hc : ContDiffAt ℝ 2 g 0 := by
    have hu : ContDiffAt ℝ 2 φ (c.N c.z + (0:ℝ) • c.E i) := by
      simpa using h.regular.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)
    exact hu.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
  rw [h.yy_eq,h.value,ratio]
  refine (lemma_5_3 h.support (hg.symm ▸ h.positive) hc hq (r.rho i)).trans_eq ?_
  rw [hg,Real.rpow_sub h.positive,Real.rpow_one]
  unfold g
  ring

end Power

end ParabolicCurvature.Evolution
