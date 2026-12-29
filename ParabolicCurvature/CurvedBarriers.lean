import ParabolicCurvature.CurvedRadial
import ParabolicCurvature.EvolutionCurvedHyperbolic
import ParabolicCurvature.EvolutionCurvedDeSitter

/-! # The constant radial graphs as barriers

At a critical point the induced metric is ϑ² times the round metric.
On a unit direction for the round metric the second fundamental form
is ϑϑ′ − σ ∇²r. Thus strict convexity at zero slope is a convex
condition on the second derivatives. -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis
namespace RadialEquation

open Real
open ParabolicCurvature.Evolution.HyperbolicMotion (point normal)

variable {n : ℕ} {a b : ℝ} {F : (Fin n → ℝ) → ℝ} {m : CurvedLaw}
    {R : RadialEquation F m} {w d : ℝ → ℝ} {p : ℝ → Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

/-- The jet stores ∇²r + r g, so r must be subtracted to recover ∇²r. -/
def polarForm (m : CurvedLaw) (w d : ℝ → ℝ) (z : Point n) (v : Directions n) :=
  w z.1.2.1 * d z.1.2.1 - m.σ * (⟪v.val,z.1.2.2 v.val⟫ - z.1.2.1)

/-- The domain of the equation at zero slope. The height interval can
be chosen slightly larger than the annulus. -/
structure PolarDomain (R : RadialEquation F m) (a b : ℝ) (w d : ℝ → ℝ)
    (J : Set ℝ) : Prop where
  interval : Convex ℝ J
  inside : Icc a b ⊆ J
  heights : ∀ z ∈ R.Ω, z.1.2.1 ∈ J
  positive : ∀ r ∈ J, 0 < w r ∧ 0 < d r
  strict : ∀ z : Point n, ‖z.1.1‖ = 1 → z.2 = 0 → z.1.2.1 ∈ J →
    (z ∈ R.Ω ↔ ∀ v : Directions n, ⟪z.1.1,v.val⟫ = 0 → 0 < polarForm m w d z v)

/-- Identify the curvature and prescribed function of a graph at zero
slope. Each eigenvalue is evaluated in a unit principal direction. -/
structure CriticalGeometry (R : RadialEquation F m) (a b : ℝ)
    (w d : ℝ → ℝ) (p : ℝ → Ambient n → ℝ) : Prop where
  interval : ∃ J, R.PolarDomain a b w d J
  principal : ∀ z ∈ R.Ω, ‖z.1.1‖ = 1 → z.2 = 0 → ∀ i, ∃ v : Directions n,
    ⟪z.1.1,v.val⟫ = 0 ∧ w z.1.2.1 ^ 2 * R.κ z i = polarForm m w d z v
  datum : ∀ z ∈ R.Ω, ‖z.1.1‖ = 1 → z.2 = 0 → z.1.2.1 ∈ Icc a b →
    R.f z = p z.1.2.1 z.1.1

theorem polarForm_constant (m : CurvedLaw) (w d : ℝ → ℝ) (r : ℝ) (x v : Directions n)
    (hv : ⟪x.val,v.val⟫ = 0) :
    polarForm m w d (data (fun _ => r) x.val) v = w r * d r := by
  change w r * d r - m.σ * (⟪v.val,(Short.state (fun _ => r) x.val).2.2 v.val⟫ - r) = _
  rw [Short.state_form _ _ _ _ hv hv]
  simp [Newton.form]

theorem round_slope (r : ℝ) (x : Directions n) : (data (fun _ => r) x.val).2 = 0 := by
  simp [data,slope]

namespace PolarDomain

variable {J : Set ℝ} (H : R.PolarDomain a b w d J)
include H

theorem round_mem {r : ℝ} (hr : r ∈ J) (x : Directions n) :
    data (fun _ => r) x.val ∈ R.Ω := by
  apply (H.strict (data (fun _ => r) x.val) (unit_norm x) (round_slope r x) hr).mpr
  intro v hv
  rw [polarForm_constant m w d r x v hv]
  exact mul_pos (H.positive r hr).1 (H.positive r hr).2

theorem round {r s : ℝ} (hr : r ∈ J) (hs : s ∈ J) :
    Linked R.Ω (fun _ => r) (fun _ => s) := by
  intro t ht x
  have hh : t * (r - s) + s ∈ J := by
    have hu := H.interval hr hs ht.1 (sub_nonneg.mpr ht.2) (by ring)
    simpa only [smul_eq_mul,show t*r+(1-t)*s = t*(r-s)+s by ring] using hu
  let z := betweenData (fun _ => r) (fun _ => s) t x.val
  have hz : z.1.1 = x.val := between_base _ _ _ _
  have h₀ : z.2 = 0 := by
    change t • ((data (fun _ => r) x.val).2 - (data (fun _ => s) x.val).2) +
      (data (fun _ => s) x.val).2 = 0
    simp [round_slope]
  apply (H.strict z (hz ▸ unit_norm x) h₀ hh).mpr
  intro v hv
  rw [hz] at hv
  have h₁ (c : ℝ) : ⟪v.val,(data (fun _ => c) x.val).1.2.2 v.val⟫ = c := by
    change ⟪v.val,(Short.state (fun _ => c) x.val).2.2 v.val⟫ = c
    rw [Short.state_form _ _ _ _ hv hv]
    simp [Newton.form]
  have h₂ : ⟪v.val,z.1.2.2 v.val⟫ = z.1.2.1 := by
    change ⟪v.val,t • ((data (fun _ => r) x.val).1.2.2 v.val -
      (data (fun _ => s) x.val).1.2.2 v.val) + (data (fun _ => s) x.val).1.2.2 v.val⟫ =
        t * (r-s) + s
    rw [inner_add_right,real_inner_smul_right,inner_sub_right,h₁,h₁]
  rw [polarForm,h₂,sub_self,mul_zero,sub_zero]
  exact mul_pos (H.positive _ hh).1 (H.positive _ hh).2

theorem fiber {z y : Point n} (hz : z ∈ R.Ω) (hy : y ∈ R.Ω)
    (hu : ‖z.1.1‖ = 1) (hx : z.1.1 = y.1.1)
    (hr : z.1.2.1 = y.1.2.1) (h₁ : z.2 = 0) (h₂ : y.2 = 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t • (z-y) + y ∈ R.Ω := by
  let q := t • (z-y) + y
  have hx' : q.1.1 = z.1.1 := by change t • (z.1.1-y.1.1)+y.1.1 = _; simp [hx]
  have hr' : q.1.2.1 = z.1.2.1 := by change t * (z.1.2.1-y.1.2.1) + y.1.2.1 = _; simp [hr]
  have hq : q.2 = 0 := by change t • (z.2-y.2)+y.2 = 0; simp [h₁,h₂]
  apply (H.strict q (by rw [hx']; exact hu) hq (by rw [hr']; exact H.heights z hz)).mpr
  intro v hv
  rw [hx'] at hv
  have hp := (H.strict z hu h₁ (H.heights z hz)).mp hz v hv
  have hp' := (H.strict y (by rw [← hx]; exact hu) h₂ (H.heights y hy)).mp hy v
    (by rw [← hx]; exact hv)
  have he : polarForm m w d q v =
      t * polarForm m w d z v + (1-t) * polarForm m w d y v := by
    have hf : q.1.2.2 v.val = t • (z.1.2.2 v.val - y.1.2.2 v.val) + y.1.2.2 v.val := rfl
    simp only [polarForm,hr',hr,hf,inner_add_right,real_inner_smul_right,inner_sub_right]
    ring
  rw [he]
  rcases ht.1.eq_or_lt with he|he
  · rw [← he]; simpa
  exact add_pos_of_pos_of_nonneg (mul_pos he hp) (mul_nonneg (sub_nonneg.mpr ht.2) hp'.le)

theorem contact (g : Ambient n → ℝ) (hs : Newton.Smooth g) (x : Directions n)
    (hz : data g x.val ∈ R.Ω) (c : ℝ) (hc : c ≠ 0)
    (hm : ∀ y : Directions n, c*g y.val ≤ c*g x.val) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    betweenData g (fun _ => g x.val) r x.val ∈ R.Ω := by
  have h₀ := (smul_eq_zero.mp (slope_zero ((hs x).of_le (by simp)) hm)).resolve_left hc
  exact H.fiber hz (H.round_mem (H.heights _ hz) x) (unit_norm x) rfl rfl h₀
    (round_slope _ _) hr

end PolarDomain

namespace CriticalGeometry

variable (H : R.CriticalGeometry a b w d p)
include H

theorem round_values {r : ℝ} (hr : r ∈ Icc a b) (x : Directions n) :
    data (fun _ => r) x.val ∈ R.Ω ∧
    R.κ (data (fun _ => r) x.val) = (fun _ => d r / w r) ∧
    R.f (data (fun _ => r) x.val) = p r x.val := by
  obtain ⟨J,D⟩ := H.interval
  have hz := D.round_mem (D.inside hr) x
  refine ⟨hz,?_,H.datum _ hz (unit_norm x) (round_slope r x) hr⟩
  funext i
  obtain ⟨v,hv,he⟩ := H.principal _ hz (unit_norm x) (round_slope r x) i
  rw [polarForm_constant m w d r x v hv] at he
  have hw := (D.positive _ (D.inside hr)).1
  change w r ^ 2 * R.κ (data (fun _ => r) x.val) i = w r * d r at he
  apply (eq_div_iff hw.ne').mpr
  apply mul_left_cancel₀ hw.ne'
  linarith only [he]

theorem barriers (hab : a < b)
    (hl : ∀ x : Directions n,
      0 ≤ m.σ * m.law.speed (F (fun _ => d a / w a)) (p a x.val))
    (hu : ∀ x : Directions n,
      m.σ * m.law.speed (F (fun _ => d b / w b)) (p b x.val) ≤ 0) : R.Barriers a b := by
  obtain ⟨J,D⟩ := H.interval
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  refine ⟨hab,?_,?_,D.round_mem (D.inside ha),D.round_mem (D.inside hb),D.contact,?_⟩
  · intro x
    obtain ⟨hz,hκ,hf⟩ := H.round_values ha x
    rw [R.equation _ hz,hκ,hf,mul_left_comm m.σ]
    exact mul_nonneg (R.tilt _ hz).le (hl x)
  · intro x
    obtain ⟨hz,hκ,hf⟩ := H.round_values hb x
    rw [R.equation _ hz,hκ,hf,mul_left_comm m.σ]
    exact mul_nonpos_of_nonneg_of_nonpos (R.tilt _ hz).le (hu x)
  intro z hz r hr
  apply D.round (D.heights _ hz) (D.inside _)
  rcases hr with h|h
  · exact h.symm ▸ ha
  exact (show r = b from h).symm ▸ hb

end CriticalGeometry

abbrev SphereGeometry (R : RadialEquation F .riemannian) (f : SphericalDatum n)
    (a b : ℝ) :=
  R.CriticalGeometry a b sin cos fun r u =>
    f (sin r,RoundSphere.point r u,RoundSphere.normal r u)

abbrev HyperbolicGeometry (R : RadialEquation F .riemannian) (f : HyperbolicDatum n)
    (a b : ℝ) :=
  R.CriticalGeometry a b sinh cosh fun r u => f (sinh r,point r u,normal r u)

abbrev DeSitterGeometry (R : RadialEquation F .deSitter) (f : DeSitterDatum n)
    (a b : ℝ) :=
  R.CriticalGeometry a b cosh sinh fun r u => f (cosh r,normal r u,point r u)

abbrev PowerGeometry (R : RadialEquation F .deSitterPower) (ψ : Ambient (n+1) → ℝ)
    (q a b c : ℝ) :=
  R.CriticalGeometry a b cosh sinh fun r u => c * cosh r ^ (1-q) * ψ (point r u)

theorem barriers_sphere {R : RadialEquation F .riemannian} {f : SphericalDatum n}
    (h₁ : Assumption31i F) (hp : SphericalData F f a b) (H : R.SphereGeometry f a b) :
    R.Barriers a b := by
  apply H.barriers hp.order
  · intro x
    rw [CurvedLaw.σ,one_mul]
    have ha := RoundSphere.warping_pos hp.inner (hp.order.trans hp.outer)
    apply Law.nonnegative _ (h₁.positive _ (fun _ => div_pos ha.2 ha.1))
    have hh := hp.lower x
    dsimp only at hh
    rw [RoundSphere.geodesicSphere_support] at hh
    exact hh
  intro x
  simp only [CurvedLaw.σ,one_mul,CurvedLaw.law,Law.speed,sub_nonpos]
  have hb := RoundSphere.warping_pos (hp.inner.trans hp.order) hp.outer
  have hx := RoundSphere.point_mem_annulus hp.inner.le (by linarith [hp.outer,Real.pi_pos])
    (right_mem_Icc.mpr hp.order.le) x
  have hu : RoundSphere.normal b x.val ∈ sphere (0 : Ambient (n+1)) 1 :=
    by simp [RoundSphere.normal_unit]
  apply inv_anti₀ (hp.positive _ hb.1 _ hx ⟨_,hu⟩)
  have hh := hp.upper x
  dsimp only at hh
  rw [RoundSphere.geodesicSphere_support] at hh
  exact hh

theorem barriers_hyperbolic {R : RadialEquation F .riemannian} {f : HyperbolicDatum n}
    (h₁ : Assumption31i F) (hp : HyperbolicData F f a b) (H : R.HyperbolicGeometry f a b) :
    R.Barriers a b := by
  apply H.barriers hp.order
  · intro x
    rw [CurvedLaw.σ,one_mul]
    exact Law.nonnegative _ (h₁.positive _ (fun _ =>
      div_pos (cosh_pos a) (sinh_pos_iff.mpr hp.inner))) (hp.lower x)
  intro x
  simp only [CurvedLaw.σ,one_mul,CurvedLaw.law,Law.speed,sub_nonpos]
  have hb := hp.inner.trans hp.order
  have hx : point b x.val ∈ Evolution.HyperbolicMotion.annulus n a b := by
    refine ⟨Evolution.HyperbolicMotion.point_unit b x,?_⟩
    rw [Evolution.HyperbolicMotion.point_axial]
    exact right_mem_Icc.mpr (cosh_le_cosh.mpr (by rw [abs_of_pos hp.inner,abs_of_pos hb]; exact hp.order.le))
  exact inv_anti₀ (hp.positive _ (sinh_pos_iff.mpr hb) _ hx _
    (Evolution.HyperbolicMotion.normal_unit b x)) (hp.upper x)

theorem barriers_deSitter {R : RadialEquation F .deSitter} {f : DeSitterDatum n}
    (h₁ : Assumption31i F) (hp : DeSitterData F f a b) (H : R.DeSitterGeometry f a b) :
    R.Barriers a b := by
  apply H.barriers hp.order
  · intro x
    simp only [CurvedLaw.σ,CurvedLaw.law,Law.speed,neg_one_mul,neg_nonneg,sub_nonpos,
      ← tanh_eq_sinh_div_cosh]
    have hx : normal a x.val ∈ Evolution.DeSitterMotion.annulus n a b := by
      refine ⟨Evolution.HyperbolicMotion.normal_unit a x,?_⟩
      rw [Evolution.HyperbolicMotion.normal_axial]
      exact left_mem_Icc.mpr (sinh_le_sinh.mpr hp.order.le)
    exact inv_anti₀ (hp.positive _ (cosh_pos a) _ hx _ (Evolution.HyperbolicMotion.point_unit a x)
      (by rw [Evolution.HyperbolicMotion.point_axial]; exact cosh_pos _)) (hp.lower x)
  intro x
  simp only [CurvedLaw.σ,neg_one_mul,neg_nonpos,← tanh_eq_sinh_div_cosh]
  have ht : 0 < tanh b := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr (hp.inner.trans hp.order)) (cosh_pos _)
  exact Law.nonnegative _ (h₁.positive _ (fun _ => ht)) (hp.upper x)

theorem barriers_power {R : RadialEquation F .deSitterPower} {q c : ℝ}
    {ψ : Ambient (n+1) → ℝ} (h₁ : Assumption31i F) (ha : 0 < a) (hab : a < b)
    (hl : ∀ u : Directions n, c * cosh a ^ (1-q) * ψ (point a u.val) < n * tanh a)
    (hu : ∀ u : Directions n, n * tanh b < c * cosh b ^ (1-q) * ψ (point b u.val))
    (H : R.PowerGeometry ψ q a b c) : R.Barriers a b := by
  have hv (r : ℝ) (hr : 0 < r) : F (fun _ => sinh r / cosh r) = n*tanh r := by
    rw [Evolution.value_const h₁ (div_pos (sinh_pos_iff.mpr hr) (cosh_pos _)),
      tanh_eq_sinh_div_cosh,mul_comm]
  apply H.barriers hab
  · intro u
    simp only [CurvedLaw.σ,CurvedLaw.law,Law.speed,neg_one_mul,neg_nonneg,sub_nonpos,hv _ ha]
    exact (hl u).le
  intro u
  simp only [CurvedLaw.σ,CurvedLaw.law,Law.speed,neg_one_mul,neg_nonpos,sub_nonneg,hv _ (ha.trans hab)]
  exact (hu u).le

end RadialEquation

end ParabolicCurvature.Analysis
