import ParabolicCurvature.Compare
import ParabolicCurvature.ParabolicRegularity

/-! # The radial equation and the two barriers

The inverse flow starts on the inner sphere in the Riemannian case
and on the outer sphere in de Sitter space. The power flow of Section
5.3 starts on the inner sphere in de Sitter space. -/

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


/-- These are the three choices of signature and speed in Sections 5.1 and 5.3. -/
inductive CurvedLaw
  | riemannian
  | deSitter
  | deSitterPower

namespace CurvedLaw

def σ : CurvedLaw → ℝ
  | .riemannian => 1
  | .deSitter => -1
  | .deSitterPower => -1

def law : CurvedLaw → Law
  | .deSitterPower => .direct
  | .riemannian => .reciprocal
  | .deSitter => .reciprocal

def initial : CurvedLaw → ℝ → ℝ → ℝ
  | .deSitter => fun _ b => b
  | .riemannian => fun a _ => a
  | .deSitterPower => fun a _ => a

end CurvedLaw

variable {m : CurvedLaw}

/-- The scalar equation for a radial graph. The compactness and curvature
estimates are proved separately. The factor v is positive also in the
spacelike case. -/
structure RadialEquation (F : (Fin n → ℝ) → ℝ) (m : CurvedLaw) where
  Ω : Set (Point n)
  G : Point n → ℝ
  v : Point n → ℝ
  κ : Point n → Fin n → ℝ
  f : Point n → ℝ
  domain : IsOpen Ω
  smooth : ContDiffOn ℝ ∞ G Ω
  elliptic : Parabolic G Ω
  tilt : ∀ z ∈ Ω, 0 < v z
  continuous : ContinuousOn v Ω
  convex : ∀ z ∈ Ω, κ z ∈ gammaPlus n
  equation : ∀ z ∈ Ω, G z = m.σ * (v z * m.law.speed (F (κ z)) (f z))

namespace RadialEquation

variable (R : RadialEquation F m)

def residual (z : Point n) := m.law.speed (F (R.κ z)) (R.f z)

def curvature (u : ℝ → Ambient n → ℝ) (t : ℝ) (x : Directions n) :=
  R.κ (data (u t) x.val)

/-- At a critical point the gradient is zero, so the interpolation
to the round slice of the same height varies only the Hessian. The
second domain condition connects round slices to the barriers. -/
structure Barriers (a b : ℝ) : Prop where
  order : a < b
  lower : ∀ x : Directions n, 0 ≤ R.G (data (fun _ => a) x.val)
  upper : ∀ x : Directions n, R.G (data (fun _ => b) x.val) ≤ 0
  inner : ∀ x : Directions n, data (fun _ => a) x.val ∈ R.Ω
  outer : ∀ x : Directions n, data (fun _ => b) x.val ∈ R.Ω
  contact : ∀ g : Ambient n → ℝ, Newton.Smooth g → ∀ x : Directions n, data g x.val ∈ R.Ω →
    ∀ c : ℝ, c ≠ 0 → (∀ y : Directions n, c*g y.val ≤ c*g x.val) →
    ∀ r ∈ Icc (0:ℝ) 1, betweenData g (fun _ => g x.val) r x.val ∈ R.Ω
  round : ∀ z ∈ R.Ω, ∀ d ∈ ({a,b} : Set ℝ), Linked R.Ω (fun _ => z.1.2.1) (fun _ => d)

abbrev Finite (a b T : ℝ) (u : ℝ → Ambient n → ℝ) :=
  u 0 = (fun _ => m.initial a b) ∧ Flow R.G R.Ω (Icc 0 T) u

variable {R}

theorem Barriers.initial (A : R.Barriers a b) (x : Directions n) :
    data (fun _ => m.initial a b) x.val ∈ R.Ω := by
  cases m with
  | riemannian | deSitterPower => exact A.inner x
  | deSitter => exact A.outer x

private theorem contact_rate {g h : Ambient n → ℝ} (x : Directions n)
    (hl : ∀ r ∈ Icc (0:ℝ) 1, betweenData g h r x.val ∈ R.Ω) :
    ∃ r ∈ Icc (0:ℝ) 1, R.G (data g x.val) - R.G (data h x.val) =
      fderiv ℝ R.G (betweenData g h r x.val) (data g x.val - data h x.val) := by
  let V := data g x.val - data h x.val
  let D := fun r => betweenData g h r x.val
  have hd (r : ℝ) : HasDerivAt D V r := by
    simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const V).add_const (data h x.val)
  have he (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      HasDerivAt (R.G ∘ D) (fderiv ℝ R.G (D r) V) r :=
    ((R.smooth.contDiffAt (R.domain.mem_nhds (hl r hr))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt r (hd r)
  obtain ⟨r,hr,h'⟩ := exists_hasDerivAt_eq_slope (R.G ∘ D) (fun r => fderiv ℝ R.G (D r) V)
    zero_lt_one (fun r hr => (he r hr).continuousAt.continuousWithinAt)
    (fun r hr => he r (Ioo_subset_Icc_self hr))
  have h₁ : D 1 = data g x.val := by simp [D,betweenData]
  have h₀ : D 0 = data h x.val := by
    exact (congrArg (· + data h x.val) (zero_smul ℝ V)).trans (zero_add _)
  rw [Function.comp_apply,Function.comp_apply,h₁,h₀,sub_zero,div_one] at h'
  exact ⟨r,Ioo_subset_Icc_self hr,h'.symm⟩

private theorem critical (A : R.Barriers a b) (hs : Newton.Smooth s)
    (x : Directions n) (hx : data s x.val ∈ R.Ω)
    (c : ℝ) (hc : c ≠ 0) (hm : ∀ y : Directions n, c*s y.val ≤ c*s x.val) :
    c * R.G (data s x.val) ≤ c * R.G (data (fun _ => s x.val) x.val) := by
  classical
  let g := fun _ : Ambient n => s x.val
  obtain ⟨r,hr,h⟩ := contact_rate x (A.contact s hs x hx c hc hm)
  let D := fun z : Ambient n => if z = x.val then fderiv ℝ R.G (betweenData s g r z)
    else fderiv ℝ R.G (data (fun _ => a) z)
  have he : Elliptic D := by
    intro y v hv
    by_cases hxy : y.val = x.val
    · simp only [D,hxy,ite_true]
      exact R.elliptic _ (A.contact s hs x hx c hc hm r hr) v (by
        rw [between_base,← hxy]; exact hv)
    simp only [D,ite_eq_right hxy]
    exact R.elliptic _ (A.inner y) v hv
  have hv := at_max (a:=c) (u:=x) he
    (((hs x).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).sub
      (show ContDiffAt ℝ 2 g x.val from contDiffAt_const))
    (fun y => by simp only [g,mul_sub]; exact sub_le_sub_right (hm y) _)
  have hΔ : data s x.val - data g x.val = delta (fun y => s y - g y) x.val := by
    rw [data_eq,data_eq,add_sub_add_left_eq_sub,delta_sub ((hs x).of_le (by simp)) contDiffAt_const]
  rw [← sub_nonpos,← mul_sub,h,hΔ]
  simpa only [D,g,ite_true,sub_self,mul_zero] using hv

private theorem compare (A : R.Barriers a b) (H : R.Finite a b T u)
    {d c : ℝ} (hd : d ∈ ({a,b} : Set ℝ)) (hc : c ≠ 0)
    (h₀ : c * (m.initial a b - d) ≤ 0)
    (hs : ∀ x : Directions n, c * R.G (data (fun _ => d) x.val) ≤ 0)
    (t : Icc (0:ℝ) T) (x : Directions n) : c * (u t x.val - d) ≤ 0 := by
  let Q := Icc (0:ℝ) T × Directions n × Icc (0:ℝ) 1 × Directions n
  let J := fun q : Q => betweenData (fun _ => u q.1 q.2.1.val) (fun _ => d) q.2.2.1 q.2.2.2.val
  have hh (q : Q) : J q ∈ R.Ω :=
    A.round _ (H.2.eqn _ q.1.prop q.2.1).1 d hd _ q.2.2.1.prop _
  have hr : Continuous (fun q : Q => u q.1 q.2.1.val) :=
    (H.2.dataContinuous.comp (continuous_fst.prodMk continuous_snd.fst)).fst.snd.fst
  have hr' : Continuous (fun q : Q => q.2.2.2.val) :=
    continuous_subtypeVal.comp continuous_snd.snd.snd
  have hc' (v : Q → ℝ) (hv : Continuous v) :
      Continuous (fun q : Q => data (fun _ => v q) q.2.2.2.val) := by
    have h₁ : Continuous (fun q : Q => data (fun _ => 0) q.2.2.2.val) :=
      continuous_iff_continuousAt.mpr fun q =>
        (data_cd (s:=fun _ => 0) (fun _ => contDiffAt_const) q.2.2.2).continuousAt.comp
          (f:=fun a : Q => a.2.2.2.val) hr'.continuousAt
    have h₂ : Continuous (fun q : Q => delta (fun _ => 1) q.2.2.2.val) :=
      continuous_iff_continuousAt.mpr fun q =>
        (delta_cd (s:=fun _ => 1) (fun _ => contDiffAt_const) q.2.2.2).continuousAt.comp
          (f:=fun a : Q => a.2.2.2.val) hr'.continuousAt
    apply (h₁.add (hv.smul h₂)).congr
    intro q
    change data (fun _ => 0) q.2.2.2.val + v q • delta (fun _ => 1) q.2.2.2.val = _
    simp only [← delta_smul (f:=fun _ : Ambient n => (1:ℝ)) contDiffAt_const,mul_one]
    exact (by simpa only [zero_add] using
      (data_add (f:=fun _ : Ambient n => (0:ℝ)) (g:=fun _ => v q) (x:=q.2.2.2.val)
        contDiffAt_const contDiffAt_const).symm)
  have hj : Continuous J := ((continuous_subtypeVal.comp continuous_snd.snd.fst).smul
    ((hc' _ hr).sub (hc' _ (continuous_const (y:=d))))).add (hc' _ continuous_const)
  obtain ⟨C,hC⟩ := Flow.potential R.domain R.smooth hj hh hr'
  let w := fun r y => u r y - d
  have hw : Continuous (fun q : Directions n × Icc (0:ℝ) T => w q.2 q.1.val) :=
    ((H.2.dataContinuous.comp continuous_swap).fst.snd.fst).sub continuous_const
  refine signed_maximum (u:=w) (a:=c) (C:=C) hw (by unfold w; rw [H.1]; exact fun _ => h₀) ?_ t x
  intro r h y hp hm
  have ht := Ioc_subset_Icc_self h
  have hmax (z : Directions n) : c * u r z.val ≤ c * u r y.val := by
    have hm' := hm z
    simp only [w,mul_sub] at hm'
    linarith only [hm']
  have hb := critical A (H.2.smooth ht) y (H.2.eqn _ ht y).1 c hc hmax
  let g := fun _ : Ambient n => u r y.val
  have hl : Linked R.Ω g (fun _ => d) := A.round _ (H.2.eqn _ ht y).1 d hd
  have he := between_max (a:=c) (x:=y) R.domain R.smooth R.elliptic hl
    contDiffAt_const contDiffAt_const (C:=C) (fun l h => hC (⟨r,ht⟩,y,⟨l,h⟩,y)) hp
    (fun _ => le_rfl)
  refine ⟨_,(H.2.eqn r ht y).2.sub_const d,?_⟩
  rw [mul_sub] at he
  unfold g at he
  unfold w
  linarith only [hs y,hb,he]

theorem annulus (A : R.Barriers a b) (H : R.Finite a b T u)
    (ht : t ∈ Icc 0 T) (x : Directions n) : u t x.val ∈ Icc a b := by
  have ha : a ≤ m.initial a b := by cases m <;> first | exact A.order.le | exact le_rfl
  have hb : m.initial a b ≤ b := by cases m <;> first | exact A.order.le | exact le_rfl
  constructor
  · have hh := compare A H (d:=a) (c:=-1) (by simp) (by norm_num)
      (by simpa using ha) (by simpa using A.lower) ⟨t,ht⟩ x
    simpa using hh
  have hh := compare A H (d:=b) (c:=1) (by simp) one_ne_zero
    (by simpa using hb) (by simpa using A.upper) ⟨t,ht⟩ x
  simpa using hh

end RadialEquation

end ParabolicCurvature.Analysis
