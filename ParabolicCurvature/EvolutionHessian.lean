import ParabolicCurvature.EvolutionData

/-! # The spatial Hessian of the prescribed function -/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace ParabolicCurvature.Evolution

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

variable {c : Chart n U V} {r : c.Radial}

theorem Chart.Frame.symmetric_first (h : c.Frame) (i j k : Fin n) :
    D (c.e k) (c.A i j) c.z = D (c.e k) (c.A j i) c.z := by
  rw [← h.Dh,← h.Dh j i]
  apply D_congr
  filter_upwards [h.second_form i j,h.second_form j i,
    (h.Xreg.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with y hy hy' hh
  rw [hy,hy']
  rw [DD hh,DD hh,(hh.isSymmSndFDerivAt (by simp)).eq (c.e j) (c.e i)]

namespace Datum
variable (d : Datum r)
open Chart

/-- Differential of the triple (s,x,ν) in a principal direction. -/
def direction (r : c.Radial) (i : Fin n) : Args V :=
  (c.κ i * r.rho i,c.E i,c.κ i • c.E i)

/-- The nine second derivative terms in Lemma 4.2 written as one bilinear form. -/
def hess (i j : Fin n) :=
  fderiv ℝ (fderiv ℝ d.φ) (args r c.z) (direction r j) (direction r i)

def lower (i : Fin n) :=
  c.κ i * (c.σ * d.ds * (r.theta c.z - c.κ i * r.s c.z) -
    c.σ * d.dx (c.N c.z) - c.K * d.dn (c.X c.z))

theorem direction_eq (h : c.Frame) (i : Fin n) :
    D (c.e i) (args r) c.z = direction r i := by
  rw [D_args h,r.support_first h,h.Ni]
  rfl

theorem hessian (h : c.Frame) (i j : Fin n) :
    D (c.e j) (D (c.e i) d.value) c.z =
      d.hess i j + d.lower i * δ i j + ∑ l, D (c.e l) (c.A i j) c.z * d.drift l := by
  have he (l : Fin n) : D (c.e j) (c.A l i) c.z = D (c.e l) (c.A i j) c.z := by
    rw [h.symmetric_first l i,h.codazzi i l j]
  have hx : D (c.e j) (D (c.e i) c.X) c.z = δ j i • c.border i := h.gaussian j i
  have hb : δ j i = δ i j := by simp [δ,eq_comm]
  unfold value
  rw [DD_comp _ _ d.smooth (reg_args h),DD_args h,d.splitD,direction_eq h,direction_eq h,
    r.support_second h,h.normal_second,hx,h.gaussian,hb]
  have hs : ∑ l, D (c.e l) (c.A i j) c.z * d.drift l =
      d.ds * (∑ l, D (c.e l) (c.A i j) c.z * r.rho l) +
      (∑ l, D (c.e l) (c.A i j) c.z * d.dn (c.E l)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [drift]; ring
  rw [hs]
  simp only [border,he,map_smul,map_add,map_sum,map_sub,smul_eq_mul,d.radialX,d.radialN,
    lower,hess]
  ring

/-- Expansion into the blocks indexed by s, x and the Gauss map. -/
theorem hess_blocks (i j : Fin n) :
    let B := fderiv ℝ (fderiv ℝ d.φ) (args r c.z)
    let T (l : Fin n) : Args V := (c.κ l * r.rho l,0,0)
    let X (l : Fin n) : Args V := (0,c.E l,0)
    let N (l : Fin n) : Args V := (0,0,c.κ l • c.E l)
    d.hess i j =
      B (X j) (X i) + B (T j) (X i) + B (N j) (X i) +
      B (X j) (T i) + B (T j) (T i) + B (N j) (T i) +
      B (X j) (N i) + B (T j) (N i) + B (N j) (N i) := by
  intro B T X N
  have hh (l) : direction r l = X l + T l + N l := by ext <;> simp [X,T,N,direction]
  change B (direction r j) (direction r i) = _
  rw [hh,hh]
  simp only [map_add,app_add]
  ring

end Datum

end ParabolicCurvature.Evolution
