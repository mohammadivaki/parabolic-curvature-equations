import ParabolicCurvature.QuadDatum

/-! # Principal frames for the scalar flows in the three quadrics -/
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open LabelFlow Continuation Space
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ}
    {u : ℝ → Ambient n → ℝ} {s : Ambient n → ℝ}
    {m : CurvedLaw} {R : RadialEquation F m} {Z : Geometry n m a b}
    {x : Directions n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


open Real RoundSphere RadialEquation

theorem frames_sphere {R : RadialEquation F .riemannian} {f : SphericalDatum n}
    (hF : Assumption31i F) (hp : SphericalData F f a b)
    (critical : R.SphereGeometry f a b) (ht : (spherical n hp.inner hp.outer).Tilt R)
    (hκ : (spherical n hp.inner hp.outer).Principal R)
    (datum : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
      data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
      let Z := spherical n hp.inner hp.outer
      R.f (data s x.val) =
        f (sin (s x.val) * (Z.tilt s x.val)⁻¹,Z.graph s x.val,Z.normal s x.val))
    (hc : ContinuousOn R.κ R.Ω) :
    Frames (spherical n hp.inner hp.outer) R (FrameSpace n) (fun _ S =>
      S.Curved (SphericalMotion.region hp) (SphericalMotion.prescribed f) ∧
      S.Starts (SphericalMotion.initial hp hF)) := by
  let Q := sphereModel n hp.inner hp.outer
  have pos (s : Ambient n → ℝ) (x : Directions n)
      (hy : LocalData (spherical n hp.inner hp.outer) R s x) : 0 < (Q.args s x).1 := by
    have H := Geometry.At.of_jet ht hy.smooth hy.admissible hy.height
    rw [sphere_support_value]
    exact mul_pos ((spherical n hp.inner hp.outer).positive _ hy.height) (inv_pos.mpr H.pos)
  refine Q.frames (φ:=SphericalMotion.prescribed f) hF ht hκ hc ?_ ?_
  · intro s x hy
    have H := Geometry.At.of_jet ht hy.smooth hy.admissible hy.height
    obtain ⟨hl,he⟩ := spherical_law hp (pos s x hy)
      (spherical_annulus hp.inner hp.outer s x hy.height) (spherical_unit hp.inner hp.outer H)
    refine ⟨hl,he.trans ?_⟩
    rw [sphere_support_value,datum s hy.smooth x hy.admissible hy.height]
    rfl
  intro t u hu S C
  refine ⟨⟨C.K,C.signature,C.metric,C.north,?_,?_,?_,C.continuous,C.compatible,
    C.formula,C.outer⟩,?_⟩
  · intro z
    rw [C.origin,CurvedLaw.σ,neg_smul,one_smul]
  · intro z
    rw [C.position]
    exact spherical_annulus hp.inner hp.outer _ z.2 (C.regular z).height
  · intro z
    rw [C.support]
    exact pos _ z.2 (C.regular z)
  intro z hz
  have hr := left_mem_Icc.mpr hp.order.le
  refine ⟨⟨z.2,?_,?_⟩,?_⟩
  · rw [C.position,C.start z hz,hu]
    rfl
  · rw [C.normal,C.start z hz,hu]
    exact sphere_normal_constant hp.inner hp.outer hr z.2
  intro i
  rw [C.principal,C.start z hz,RadialEquation.curvature,hu]
  exact congrFun (critical.round_values hr z.2).2.1 i

theorem frames_hyperbolic {R : RadialEquation F .riemannian} {f : HyperbolicDatum n}
    (hF : Assumption31i F) (hp : HyperbolicData F f a b)
    (critical : R.HyperbolicGeometry f a b) (ht : (hyperbolic n hp.inner b).Tilt R)
    (hκ : (hyperbolic n hp.inner b).Principal R)
    (datum : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
      data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
      let Z := hyperbolic n hp.inner b
      R.f (data s x.val) =
        f (sinh (s x.val) * (Z.tilt s x.val)⁻¹,Z.graph s x.val,Z.normal s x.val))
    (hc : ContinuousOn R.κ R.Ω) :
    Frames (hyperbolic n hp.inner b) R (FrameSpace n) (fun _ S =>
      S.Curved (HyperbolicMotion.region hp) (HyperbolicMotion.prescribed f) ∧
      S.Starts (HyperbolicMotion.initial hp hF)) := by
  let Q := hyperbolicModel n hp.inner b
  have pos (s : Ambient n → ℝ) (x : Directions n)
      (hy : LocalData (hyperbolic n hp.inner b) R s x) : 0 < (Q.args s x).1 := by
    have H := Geometry.At.of_jet ht hy.smooth hy.admissible hy.height
    rw [hyperbolic_support_value]
    exact mul_pos ((hyperbolic n hp.inner b).positive _ hy.height) (inv_pos.mpr H.pos)
  refine Q.frames (φ:=HyperbolicMotion.prescribed f) hF ht hκ hc ?_ ?_
  · intro s x hy
    have H := Geometry.At.of_jet ht hy.smooth hy.admissible hy.height
    obtain ⟨hl,he⟩ := hyperbolic_law hp (pos s x hy)
      (hyperbolic_annulus hp.inner b s x hy.height) H.unit
    refine ⟨hl,he.trans ?_⟩
    rw [hyperbolic_support_value,datum s hy.smooth x hy.admissible hy.height]
    rfl
  intro t u hu S C
  refine ⟨⟨C.K,C.signature,C.metric,C.north,?_,?_,?_,C.continuous,C.compatible,
    C.formula,C.outer⟩,?_⟩
  · intro z
    rw [C.origin,CurvedLaw.σ,neg_smul,one_smul]
  · intro z
    rw [C.position]
    exact hyperbolic_annulus hp.inner b _ z.2 (C.regular z).height
  · intro z
    rw [C.support]
    exact pos _ z.2 (C.regular z)
  intro z hz
  have hr := left_mem_Icc.mpr hp.order.le
  refine ⟨⟨z.2,?_,?_⟩,?_⟩
  · rw [C.position,C.start z hz,hu]
    rfl
  · rw [C.normal,C.start z hz,hu]
    exact hyperbolic_normal_constant hp.inner hr z.2
  intro i
  rw [C.principal,C.start z hz,RadialEquation.curvature,hu]
  exact congrFun (critical.round_values hr z.2).2.1 i



theorem lorentzian_pos {hm : m.σ = -1} (ht : (lorentzian n m hm a b).Tilt R)
    (hy : LocalData (lorentzian n m hm a b) R s x) :
    0 < ((lorentzianModel n m hm a b).args s x).1 ∧
    (lorentzian n m hm a b).normal s x.val ∈ futureUnit n := by
  have H := Geometry.At.of_jet ht hy.smooth hy.admissible hy.height
  have hp := mul_pos (cosh_pos (s x.val)) (inv_pos.mpr H.pos)
  refine ⟨?_,H.unit.trans hm,?_⟩
  · rw [lorentzian_support_value]
    exact hp
  rw [lorentzian_support]
  exact hp

theorem Centers.deSitter {hm : m.σ = -1} {φ : Args (Ambient (n+1)) → ℝ}
    {S : SliceSlab F (FrameSpace n) t}
    (C : Centers (lorentzianModel n m hm a b) R φ u S)
    (ht : (lorentzian n m hm a b).Tilt R) : S.DeSitter a b := by
  refine ⟨C.K,fun z => (C.signature z).trans hm,C.metric,C.north,?_,?_,?_,?_,
    C.continuous,C.compatible⟩
  · intro z
    rw [C.origin,hm,neg_neg,one_smul]
  · intro z
    rw [C.position]
    exact (lorentzian_annulus hm a b _ z.2 (C.regular z).height).1
  · intro z
    rw [C.position]
    exact (lorentzian_annulus hm a b _ z.2 (C.regular z).height).2
  intro z
  rw [C.support]
  exact (lorentzian_pos ht (C.regular z)).1

theorem frames_deSitter {R : RadialEquation F .deSitter} {f : DeSitterDatum n}
    (hF : Assumption31i F) (hp : DeSitterData F f a b)
    (critical : R.DeSitterGeometry f a b) (ht : (deSitter n a b).Tilt R)
    (hκ : (deSitter n a b).Principal R)
    (datum : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
      data s x.val ∈ R.Ω → s x.val ∈ Icc a b →
      let Z := deSitter n a b
      R.f (data s x.val) =
        f (cosh (s x.val) * (Z.tilt s x.val)⁻¹,Z.graph s x.val,Z.normal s x.val))
    (hc : ContinuousOn R.κ R.Ω) :
    Frames (deSitter n a b) R (FrameSpace n) (fun _ S =>
      S.DeSitterReciprocal a b (DeSitterMotion.prescribed f) ∧ S.StartsOuter b) := by
  let Q := lorentzianModel n .deSitter rfl a b
  refine Q.frames (φ:=DeSitterMotion.prescribed f) hF ht hκ hc ?_ ?_
  · intro s x hy
    obtain ⟨ho,hn⟩ := lorentzian_pos ht hy
    obtain ⟨hl,he⟩ := deSitter_law hp ho
      (lorentzian_annulus (m:=.deSitter) rfl a b s x hy.height) hn
    refine ⟨hl,he.trans ?_⟩
    erw [lorentzian_support_value,datum s hy.smooth x hy.admissible hy.height]
    rfl
  intro t u hu S C
  refine ⟨⟨C.deSitter ht,C.formula,C.outer⟩,?_⟩
  intro z hz
  have hr := right_mem_Icc.mpr hp.order.le
  refine ⟨⟨z.2,?_,?_⟩,?_⟩
  · rw [C.position,C.start z hz,hu]
    rfl
  · rw [C.normal,C.start z hz,hu]
    exact lorentzian_normal_constant (m:=.deSitter) rfl hr z.2
  intro i
  rw [C.principal,C.start z hz,RadialEquation.curvature,hu,tanh_eq_sinh_div_cosh]
  exact congrFun (critical.round_values hr z.2).2.1 i



theorem frames_deSitterPower {R : RadialEquation F .deSitterPower}
    {ψ : Ambient (n+1) → ℝ} {c q : ℝ}
    (hF : Assumption31i F) (hp : HyperbolicTest ψ q) (hab : a < b)
    (critical : R.PowerGeometry ψ q a b c) (ht : (deSitterPower n a b).Tilt R)
    (hκ : (deSitterPower n a b).Principal R)
    (datum : ∀ s : Ambient n → ℝ, Newton.Smooth s → ∀ x : Directions n,
      data s x.val ∈ R.Ω → s x.val ∈ Icc a b → R.f (data s x.val) =
        c * (cosh (s x.val) / R.v (data s x.val)) ^ (1-q) *
          ψ ((deSitterPower n a b).normal s x.val))
    (hc : ContinuousOn R.κ R.Ω) :
    R.PowerFrames ψ q a b c (FrameSpace n) := by
  let Q := lorentzianModel n .deSitterPower rfl a b
  refine Q.frames (φ:=Slab.DeSitterPower.datum c q ψ) hF ht hκ hc ?_ ?_
  · intro s x hy
    obtain ⟨ho,hn⟩ := lorentzian_pos ht hy
    obtain ⟨hl,he⟩ := power_law c hp ho ((deSitterPower n a b).graph s x.val) hn
    refine ⟨hl,he.trans ?_⟩
    erw [lorentzian_support_value,datum s hy.smooth x hy.admissible hy.height,
      ← Geometry.At.tilt_eq ht hy.smooth hy.admissible hy.height,div_eq_mul_inv]
    rfl
  intro t u hu S C
  refine ⟨C.deSitter ht,C.formula,C.outer,?_⟩
  intro z hz
  have hr := left_mem_Icc.mpr hab.le
  refine ⟨⟨z.2,?_,?_⟩,?_⟩
  · rw [C.position,C.start z hz,hu]
    rfl
  · rw [C.normal,C.start z hz,hu]
    exact lorentzian_normal_constant (m:=.deSitterPower) rfl hr z.2
  intro i
  rw [C.principal,C.start z hz,RadialEquation.curvature,hu,tanh_eq_sinh_div_cosh]
  exact congrFun (critical.round_values hr z.2).2.1 i


end ParabolicCurvature.Analysis.Polar
