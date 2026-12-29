import ParabolicCurvature.Monotone
import ParabolicCurvature.EvolutionEuclidean

/-! # The relation between the motion and the Euclidean support equation

In Gauss coordinates the spatial labels are unit normals. In normal
coordinates on the moving hypersurface they are transported by the
normal flow. Changes of labels enter the construction of the charts.
-/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T : ℝ} {F : (Fin n → ℝ) → ℝ} {P f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {L : Law} {u : ℝ → Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

def Agrees (f P : PrescribedData n) (a b : ℝ) : Prop :=
  ∀ s ∈ Icc a b, ∀ x : Ambient n, ‖x‖ ∈ Icc a b → ∀ v : Directions n,
    f (s,x,v.val) = (P (s,x,v.val))⁻¹

theorem barriers_of_agrees (hp : EuclideanData P a b) (hf : Agrees f P a b) :
    Barriers f a b := by
  have ha := hp.inner
  have hb := ha.trans hp.order
  have hn (r : ℝ) (hr : 0 < r) (v : Directions n) : ‖r • v.val‖ = r := by
    rw [norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos hr]
  refine ⟨ha,hp.order,fun x => ?_,fun x => ?_⟩
  · rw [hf _ (left_mem_Icc.mpr hp.order.le) _ (by rw [hn _ ha]; exact left_mem_Icc.mpr hp.order.le) x]
    exact hp.lower x
  · have hx : ‖b • x.val‖ ∈ Icc a b := by rw [hn _ hb]; exact right_mem_Icc.mpr hp.order.le
    rw [hf _ (right_mem_Icc.mpr hp.order.le) _ hx x]
    exact ⟨inv_pos.mpr (hp.positive _ hb _ hx x),hp.upper x⟩

abbrev Cylinder (n : ℕ) (T : ℝ) := Icc (0:ℝ) T × Directions n

abbrev MotionCharts (n : ℕ) (T : ℝ) (F : (Fin n → ℝ) → ℝ) :=
  Slab (Cylinder n T) (ℝ × Ambient n) (Ambient n) F

/-- Compatibility at each chart center. No estimate on radii, speed
or height occurs in this definition. -/
structure InGaussCoordinates (S : MotionCharts n T F) (u : ℝ → Ambient n → ℝ) : Prop where
  flat : ∀ x, (S.chart x).K = 0
  riemannian : ∀ x, (S.chart x).σ = 1
  metric : ∀ x v w, (S.chart x).B v w = ⟪v,w⟫
  origin : ∀ x, (S.radial x).b = 0
  initial : ∀ x ∈ S.initial, (x.1:ℝ) = 0
  normal : ∀ x, (S.chart x).N (S.chart x).z = x.2.val
  support : ∀ x, (S.radial x).s (S.chart x).z = u x.1 x.2.val
  image : ∀ x, (S.chart x).X (S.chart x).z = position (data (u x.1) x.2.val)
  radii : ∀ x, PrincipalRadii (fun v => u x.1 v.val) x.2 (fun i => (S.κ x i)⁻¹)

variable {S : MotionCharts n T F}

theorem InGaussCoordinates.jet_radii (M : InGaussCoordinates S u)
    (H : Flow G Ω (Icc 0 T) u) (x : Cylinder n T) :
    Radii (data (u x.1) x.2.val) (fun i => (S.κ x i)⁻¹) := by
  obtain ⟨e,he,hf⟩ := Newton.principal_form (H.smooth x.1.prop) (M.radii x)
  refine ⟨(M.radii x).1,e,he,?_⟩
  rw [← hf]
  funext i j
  exact Short.state_form (u x.1) _ _ _ (he.normal i) (he.normal j)

theorem InGaussCoordinates.round (M : InGaussCoordinates S u)
    (h₀ : u 0 = fun _ => a) (x : Cylinder n T) (hx : x ∈ S.initial) (i : Fin n) :
    S.κ x i = a⁻¹ := by
  have hh := M.radii x
  rw [M.initial x hx,h₀] at hh
  have he : (S.κ x i)⁻¹ = a := congrFun (principal_constant_unique hh) i
  rw [← he, inv_inv]

structure ReciprocalMotion (S : MotionCharts n T F) (u : ℝ → Ambient n → ℝ)
    (P : PrescribedData n) : Prop extends InGaussCoordinates S u where
  formula : ∀ x, (S.datum x).φ = ParabolicCurvature.Evolution.phi P
  outer : ∀ x, (S.speed x).Φ = fun y => -y⁻¹

theorem ReciprocalMotion.euclidean (M : ReciprocalMotion S u P)
    (E : ExtendedSpeed .reciprocal F f G Ω) (hF : Assumption31i F)
    (hp : EuclideanData P a b) (hf : Agrees f P a b)
    (H : Flow G Ω (Icc 0 T) u) (hT : 0 < T) (h₀ : u 0 = fun _ => a) :
    S.Euclidean P a b := by
  have B := barriers_of_agrees hp hf
  have hb (x : Cylinder n T) := height_bounds E hF B H h₀ x.1.prop x.2
  refine ⟨⟨M.flat,M.riemannian,M.metric,M.origin,?_,?_,M.formula,M.outer⟩,?_⟩
  · intro x
    rw [M.support]
    exact (hb x).1
  · intro x
    rw [M.image]
    exact (hb x).2
  intro x
  have hh := (flow_sign E hF B H h₀ hT x.2).2 x.1 x.1.prop
  have h₁ := E.spectral.represents.value _ (H.eqn x.1 x.1.prop x.2).1 _ (M.jet_radii H x)
  have he : angle x.2.val = x.2.val := by simp [angle]
  rw [h₁] at hh
  change 0 ≤ (F (fun i => ((S.κ x i)⁻¹)⁻¹))⁻¹ - (f (u x.1 x.2.val,position (data (u x.1) x.2.val),x.2.val))⁻¹ at hh
  rw [hf _ (hb x).1 _ (hb x).2 x.2, inv_inv] at hh
  simp only [inv_inv] at hh
  rw [velocity,Curvature.speed,Function.comp_apply,M.outer,S.value,Datum.value,
    Function.comp_apply,M.formula, ParabolicCurvature.Evolution.phi,args]
  simp only [M.support,M.image,M.normal,he]
  linarith only [hh]


/-- The extension of the operator and the local normal charts needed to
pass from (5.5) to the geometric evolution in Section 4. -/
structure Realization (F : (Fin n → ℝ) → ℝ) (P : PrescribedData n) (a b : ℝ) where
  G : Point n → ℝ
  Ω : Set (Point n)
  f : PrescribedData n
  extended : ExtendedSpeed .reciprocal F f G Ω
  agrees : Agrees f P a b
  charts : ∀ T : ℝ, 0 < T → ∀ u, u 0 = (fun _ => a) → Flow G Ω (Icc 0 T) u →
    ∀ t ∈ Ioo 0 T, ∃ S : MotionCharts n t F, ReciprocalMotion S u P

theorem Realization.control (R : Realization F P a b)
    (hF : Assumption31i F) (hi : Assumption31ii F) (hp : EuclideanData P a b) :
    CurvatureControl R.G R.Ω a := by
  obtain ⟨ℓ,L,hℓ,hL,hest⟩ := Slab.round_estimate_3_2 hF hi hp
  refine ⟨L⁻¹,ℓ⁻¹,inv_pos.mpr hL,inv_pos.mpr hℓ,?_⟩
  intro T hT u hu H t ht x
  obtain ⟨b',hb',hbT⟩ := exists_between ht.2
  have ht' := ht.1.trans_lt hb'
  obtain ⟨S,hS⟩ := R.charts T hT u hu H b' ⟨ht',hbT⟩
  let p : Cylinder n b' := (⟨t,ht.1,hb'.le⟩,x)
  have H' : Flow R.G R.Ω (Icc 0 b') u :=
    H.restrict (Icc_subset_Icc_right hbT.le) (fun _ _ => rfl)
  have he := hS.euclidean R.extended hF hp R.agrees H' ht' hu
  have hh := hest S he (hS.round hu) p
  refine ⟨_,hS.jet_radii H' p,fun i => ?_⟩
  exact ⟨inv_anti₀ (S.convex p i) (hh i).2,inv_anti₀ hℓ (hh i).1⟩

end Analysis
end ParabolicCurvature
