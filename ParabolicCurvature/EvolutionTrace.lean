import ParabolicCurvature.Evolution

/-! # Evolution of the sum of the principal radii in Section 5 -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial} {b : MatrixField U n} {d : Datum r} {f : Curvature c}

def traceB (b : MatrixField U n) (y : U) := ∑ i, b i i y

theorem Inverse.trace_reg (hb : Inverse c b) : ContDiffAt ℝ ∞ (traceB b) c.z :=
  ContDiffAt.sum fun i _ => hb.reg i i

theorem Inverse.trace_eq (hb : Inverse c b) (h : c.Frame) :
    traceB b c.z = ∑ i, (c.κ i)⁻¹ := by simp [traceB,hb.entry h,Chart.δ]

theorem Inverse.trace_D (hb : Inverse c b) (v : U) :
    D v (traceB b) c.z = ∑ i, D v (b i i) c.z :=
  D_sum _ fun i => diff (hb.reg i i)

theorem Inverse.trace_L (hb : Inverse c b) (f : Curvature c) :
    f.L (traceB b) = ∑ i, f.L (b i i) := by
  have he (v : U) :
      D v (D v (traceB b)) c.z = ∑ i, D v (D v (b i i)) c.z :=
    DD_sum _ _ fun i => hb.reg i i
  simp only [Curvature.L,hb.trace_D,he,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun k i => f.prime * (f.w k * D (c.e k) (D (c.e k) (b i i)) c.z))]

namespace Datum

def xDir (c : Chart n U V) (i : Fin n) : Args V := (0,c.E i,0)
def yDir (r : c.Radial) (i : Fin n) : Args V := (r.rho i,0,c.E i)

variable (d)
def H := fderiv ℝ (fderiv ℝ d.φ) (args r c.z)

def xx (i : Fin n) := d.H (xDir c i) (xDir c i)
def yy (i : Fin n) := d.H (yDir r i) (yDir r i)

def linearPart (i : Fin n) :=
  c.σ * d.ds * r.theta c.z - c.σ * d.dx (c.N c.z) - c.K * d.dn (c.X c.z) +
    d.H (xDir c i) (yDir r i) + d.H (yDir r i) (xDir c i)

def constantPart (i : Fin n) := d.yy i - c.σ * d.ds * r.s c.z

theorem expand (i : Fin n) :
    d.lower i + d.hess i i =
      d.xx i + c.κ i * d.linearPart i + c.κ i ^ 2 * d.constantPart i := by
  have hp : direction r i = xDir c i + c.κ i • yDir r i := by
    ext <;> simp [direction,xDir,yDir]
  change d.lower i + d.H (direction r i) (direction r i) = _
  rw [hp]
  simp only [map_add,map_smul,app_add,app_smul,smul_eq_mul,lower,xx,yy,linearPart,constantPart]
  ring

end Datum

/-- Linearized operator including the tangential drift. -/
def driftL (d : Datum r) (f : Curvature c) (u : U → ℝ) :=
  f.L u + ∑ l, D (c.e l) u c.z * d.drift l

def goodTerm (f : Curvature c) (i : Fin n) :=
  f.quadratic i i + 2 * f.prime * inverseTerm f i i

def traceTerm (d : Datum r) (f : Curvature c) (i : Fin n) :=
  (c.κ i)⁻¹ ^ 2 * (c.K * (velocity d f c.z - f.prime * f.value c.z) + d.xx i - goodTerm f i) +
  (c.κ i)⁻¹ * d.linearPart i + d.constantPart i

private theorem trace_component (h : c.Motion (velocity d f)) (hb : Inverse c b) (i : Fin n) :
    driftL d f (b i i) =
      (-c.σ * f.prime * f.square + c.K * f.prime * f.tr) * (c.κ i)⁻¹ +
      c.σ * (f.prime * f.value c.z + velocity d f c.z) + traceTerm d f i := by
  have hi := lemma_4_3 f h.toFrame hb i i
  rw [f.tensorL_eq h.toFrame,lemma_4_2 d f h] at hi
  have hd : ∑ l, D (c.e l) (b i i) c.z * d.drift l =
      -((c.κ i)⁻¹ * (c.κ i)⁻¹) * ∑ l, D (c.e l) (c.A i i) c.z * d.drift l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hb.first h.toFrame]; ring
  rw [driftL,hi,hd,traceTerm,goodTerm,reaction,
    show Chart.δ i i = 1 by simp [Chart.δ]]
  have he := d.expand i
  rw [show d.hess i i = _ from eq_sub_of_add_eq' he]
  have hk := hb.nonzero h.toFrame i
  field_simp
  ring

/-- Exact evolution before discarding the quadratic form controlled by (5.1). -/
theorem trace_evolution (h : c.Motion (velocity d f)) (hb : Inverse c b) :
    driftL d f (traceB b) =
      (-c.σ * f.prime * f.square + c.K * f.prime * f.tr) * traceB b c.z +
      n * (c.σ * (f.prime * f.value c.z + velocity d f c.z)) +
      ∑ i, traceTerm d f i := by
  have hh : driftL d f (traceB b) = ∑ i, driftL d f (b i i) := by
    simp only [driftL,hb.trace_L,hb.trace_D,Finset.sum_mul,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun l i => D (c.e l) (b i i) c.z * d.drift l)]
  simp only [hh,trace_component h hb,hb.trace_eq h.toFrame,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]

end ParabolicCurvature.Evolution
