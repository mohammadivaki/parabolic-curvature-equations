import ParabolicCurvature.EuclideanLaws
import ParabolicCurvature.LabelsFlow
import ParabolicCurvature.LabelsGauss

/-! # The Euclidean motion in Theorem 3.2

The moving labels are the original points of the initial sphere. Each
strictly convex slice is also represented by its inverse Gauss map.
For uniqueness we derive the scalar support equation from (3.2) by
differentiating the supporting height at a point of contact. -/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis

open LabelFlow Continuation Space

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ} {P f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {u : ℝ → Ambient n → ℝ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

/-- Smooth strictly convex embeddings with their outward normals and
support functions. The equation uses the principal curvatures at the
current point and the support in its current normal direction. -/
structure EuclideanMotion (F : (Fin n → ℝ) → ℝ) (f : PrescribedData n) (a b : ℝ) where
  X : ℝ → Ambient n → Ambient n
  ν : ℝ → Directions n → Directions n
  N : ℝ → Ambient n → Ambient n
  s : ℝ → Ambient n → ℝ
  B : ℝ → WeakLimit.Support (Ambient n) n
  model : ∀ t ∈ Ici 0, (B t).s = s t
  strict : ∀ t ∈ Ici 0, (B t).Strict
  radial : ∀ t ∈ Ici 0, ∀ z, s t z = s t (directionOf z).val
  spatial : ∀ t ∈ Ici 0, ContDiffOn ℝ ∞ (s t) (offZero n)
  joint : ∀ T : ℝ, 0 < T → ∀ m : ℕ, ContinuousOn (fun q : ℝ × Ambient n =>
    iteratedFDeriv ℝ m (s q.1) q.2) (Icc 0 T ×ˢ offZero n)
  initial : ∀ y : Directions n, X 0 y.val = a • y.val
  start : ∀ y, ν 0 y = y
  labels : ∀ t ∈ Ici 0, Labels (N t) (ν t)
  smooth_normal : ∀ t ∈ Ici 0, ∀ y : Directions n, ContDiffAt ℝ ∞ N.uncurry (t,y.val)
  smooth : ∀ t ∈ Ici 0, ∀ y : Directions n, ContDiffAt ℝ ∞ X.uncurry (t,y.val)
  outward : ∀ t ∈ Ici 0, Embedding.Outward (restrictPosition (X t)) (ν t)
  embedded : ∀ t ∈ Ici 0, Function.Injective (fun y : Directions n => X t y.val)
  immersed : ∀ t ∈ Ici 0, Immersed (restrictPosition (X t))
  position : ∀ t ∈ Ici 0, ∀ y : Directions n, X t y.val = (B t).gauss (ν t y).val
  annulus : ∀ t ∈ Ici 0, ∀ y : Directions n, ‖X t y.val‖ ∈ Icc a b
  velocity : ∀ t ∈ Ici 0, ∀ y : Directions n, HasDerivAt (fun r => X r y.val)
    ((-(f (⟪X t y.val,(ν t y).val⟫,X t y.val,(ν t y).val))⁻¹ +
      (F (fun i => ((B t).radii (ν t y) i)⁻¹))⁻¹) • (ν t y).val) t

namespace EuclideanMotion

variable (W : EuclideanMotion F f a b)

def slice (t : ℝ) (ht : t ∈ Ici 0) : EuclideanSurface n :=
  fromSupport (W.B t) (W.strict t ht)

theorem slice_position (ht : t ∈ Ici 0) (y : Directions n) :
    W.X t y.val = (W.slice t ht).X (W.ν t y).val := W.position _ ht _

theorem support (ht : t ∈ Ici 0) (y : Directions n) :
    ⟪W.X t y.val,(W.ν t y).val⟫ = W.s t (W.ν t y).val := by
  rw [W.position t ht,(W.B t).gauss_normal,W.model t ht]

theorem initial_support : W.s 0 = fun _ => a := by
  have ht : (0:ℝ) ∈ Ici 0 := mem_Ici.mpr le_rfl
  funext z
  have h := W.support ht (directionOf z)
  rw [W.start,W.initial,real_inner_smul_left,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow,mul_one] at h
  exact (W.radial 0 ht z).trans h.symm

theorem velocity_law (ht : t ∈ Ici 0) (y : Directions n) :
    HasDerivAt (fun r => W.X r y.val)
      ((-(f (⟪W.X t y.val,(W.ν t y).val⟫,W.X t y.val,(W.ν t y).val))⁻¹ +
        (F ((W.slice t ht).κ (W.ν t y)))⁻¹) • (W.ν t y).val) t := W.velocity t ht y

theorem jet_mem (E : ExtendedSpeed .reciprocal F f G Ω)
    (ht : t ∈ Ici 0) (x : Directions n) : data (W.s t) x.val ∈ Ω := by
  rw [← W.model t ht]
  refine E.contains (data (W.B t).s x.val) (unit_norm x) ?_
  refine ⟨(W.B t).positive x,fun v hv => ?_⟩
  change ⟪x.val,v.val⟫ = 0 at hv
  obtain ⟨r,hr,h⟩ := (W.B t).strict_hessian (W.strict t ht) x v hv
  change 0 < ⟪v.val,(Short.state (W.B t).s x.val).2.2 v.val⟫
  rw [Short.state_form _ _ _ _ hv hv]
  have hh : Newton.form (W.B t).s x.val v.val v.val =
      WeakLimit.radius (W.B t).s x v.val := by
    rw [Newton.form,WeakLimit.radius,real_inner_self_eq_norm_sq,unit_norm,one_pow]
    ring
  rw [hh,radius_unique (WeakLimit.hasRadius_ambient _ _ hv ((W.B t).smooth x)) h]
  exact hr

def normal (E : ExtendedSpeed .reciprocal F f G Ω) : NormalMotion G (Ici 0) W.s where
  X := W.X
  M := W.N
  ν := W.ν
  start := W.start
  labels := W.labels
  smooth_labels := W.smooth_normal
  smooth := W.smooth
  position t ht y := by rw [W.position _ ht,gauss_eq (W.model _ ht)]
  embedded := W.embedded
  immersed := W.immersed
  outward := W.outward
  velocity t ht y := by
    apply (W.velocity t ht y).congr_deriv
    have hm := W.jet_mem E ht (W.ν t y)
    rw [← W.model t ht] at hm
    rw [← W.model t ht,E.spectral.represents.value _ hm _
      (data_radii _ (W.strict _ ht) _),Law.speed,data_position,W.position _ ht,
      (W.B t).gauss_normal]
    dsimp only
    rw [sub_eq_add_neg,add_comm (-(f _)⁻¹)]
    rfl

theorem global (E : ExtendedSpeed .reciprocal F f G Ω) : Global G Ω W.s := by
  intro T hT
  refine ⟨fun _ ht => W.radial _ ht.1,fun _ ht => W.spatial _ ht.1,W.joint T hT,?_⟩
  intro t ht x
  have hi : t ∈ Ici 0 := ht.1
  refine ⟨W.jet_mem E hi x,?_⟩
  have : Nonempty (Directions n) := ⟨x⟩
  have hs : Newton.Smooth (W.s t) := by rw [← W.model t hi]; exact (W.B t).smooth
  let V : C(Directions n, ℝ) :=
    ⟨fun v => G (data (W.s t) v.val), E.smooth.continuousOn.comp_continuous
      (continuous_iff_continuousAt.mpr fun v =>
        (data_cd hs v).continuousAt.comp continuous_subtypeVal.continuousAt)
      (W.jet_mem E hi)⟩
  have h := regular_position (W.smooth t hi)
  have he : HasDerivAt (fun r => Embedding.support (restrictPosition (W.X r))) V t := by
    apply Embedding.support_hasDerivAt h.position h.velocity h.derivative
    intro v y hy
    rw [← (W.outward t hi).unique v y hy]
    have hd : dt W.X t y.val = G (data (W.s t) (W.ν t y).val) • (W.ν t y).val :=
      (W.normal E).derivative hi y
    rw [hd,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one]
    rfl
  have hv : HasDerivAt (fun r => Embedding.support (restrictPosition (W.X r)) x)
      (G (data (W.s t) x.val)) t :=
    (ContinuousMap.evalCLM ℝ (M:=ℝ) x).hasFDerivAt.comp_hasDerivAt t he
  have hx (r : ℝ) (hr : r ∈ Icc 0 T) :
      W.s r x.val = Embedding.support (restrictPosition (W.X r)) x := by
    obtain ⟨y,rfl⟩ := (W.labels r hr.1).bijective.2 x
    rw [Embedding.contact_value ((W.outward r hr.1).supporting y),
      (near_position (W.smooth r hr.1)).self_of_nhds y,W.support hr.1]
  exact hv.hasDerivWithinAt.congr hx (hx t ht)

theorem gauss_convergence {v : Ambient n → ℝ} (h : Converges W.s v)
    (hv : Newton.Smooth v) (m : ℕ) :
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (W.B t).gauss)
      (iteratedFDeriv ℝ m (inverseGauss v)) atTop (Metric.sphere (0 : Ambient n) 1) := by
  have hs (t) (ht : t ∈ Ici 0) : Newton.Smooth (W.s t) := by
    rw [← W.model t ht]
    exact (W.B t).smooth
  apply (h.inverse_gauss hs hv m).congr
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [LabelFlow.gauss_eq (W.model t ht)]
  exact fun _ _ => rfl

end EuclideanMotion

private theorem exists_motion (E : ExtendedSpeed .reciprocal F f G Ω)
    (hF : Assumption31i F) (A : Barriers f a b)
    (H : Global G Ω u) (hu : u 0 = fun _ => a)
    (Z : NormalMotion G (Ici 0) u) (h₀ : ∀ y : Directions n, Z.X 0 y.val = a • y.val) :
    ∃ W : EuclideanMotion F f a b, W.s = u ∧ W.X = Z.X ∧ W.ν = Z.ν := by
  have hp (t : ℝ) (ht : t ∈ Ici 0) : 0 < t+1 := add_pos_of_nonneg_of_pos ht one_pos
  have hm (t : ℝ) (ht : t ∈ Ici 0) : t ∈ Icc 0 (t+1) := ⟨ht,(lt_add_one _).le⟩
  have hc (t : ℝ) : ∃ B : WeakLimit.Support (Ambient n) n, t ∈ Ici 0 → B.s = u t ∧ B.Strict := by
    by_cases h : t ∈ Ici 0
    · obtain ⟨B,hB⟩ := extended_model E (H _ (hp t h)) t (hm t h)
      exact ⟨B,fun _ => hB⟩
    obtain ⟨B,_⟩ := extended_model E (H _ one_pos) 0 ⟨le_rfl,zero_le_one⟩
    exact ⟨B,fun ht => (h ht).elim⟩
  choose B hB using hc
  have hz (t : ℝ) (ht : t ∈ Ici 0) (y : Directions n) :
      Z.X t y.val = (B t).gauss (Z.ν t y).val := by
    rw [Z.position t ht,LabelFlow.gauss_eq (hB t ht).1]
  have hv (t : ℝ) (ht : t ∈ Ici 0) (y : Directions n) :
      HasDerivAt (fun r => Z.X r y.val)
      ((-(f (⟪Z.X t y.val,(Z.ν t y).val⟫,Z.X t y.val,(Z.ν t y).val))⁻¹ +
        (F (fun i => ((B t).radii (Z.ν t y) i)⁻¹))⁻¹) • (Z.ν t y).val) t := by
    apply (Z.velocity t ht y).congr_deriv
    have hh := ((H _ (hp t ht)).eqn t (hm t ht) (Z.ν t y)).1
    rw [← (hB t ht).1] at hh
    rw [← (hB t ht).1,E.spectral.represents.value _ hh _
      (data_radii _ (hB t ht).2 _),Law.speed,data_position,hz t ht,(B t).gauss_normal]
    dsimp only
    rw [sub_eq_add_neg,add_comm (-(f _)⁻¹)]
    rfl
  have hn (t : ℝ) (ht : t ∈ Ici 0) (y : Directions n) : ‖Z.X t y.val‖ ∈ Icc a b := by
    have hh := (height_bounds E hF A (H _ (hp t ht)) hu (hm t ht) (Z.ν t y)).2
    rw [← (hB t ht).1,data_position,← hz t ht] at hh
    exact hh
  let W : EuclideanMotion F f a b := {
    X := Z.X
    ν := Z.ν
    N := Z.M
    s := u
    B := B
    model := fun t ht => (hB t ht).1
    strict := fun t ht => (hB t ht).2
    radial := fun t ht => (H _ (hp t ht)).radial t (hm t ht)
    spatial := fun t ht => (H _ (hp t ht)).spatial t (hm t ht)
    joint := fun T hT => (H T hT).joint
    initial := h₀
    start := Z.start
    labels := Z.labels
    smooth_normal := Z.smooth_labels
    smooth := Z.smooth
    outward := Z.outward
    embedded := Z.embedded
    immersed := Z.immersed
    position := hz
    annulus := hn
    velocity := hv }
  exact ⟨W,rfl,rfl,rfl⟩

/-- Theorem 3.2 in Euclidean space. The support functions and inverse
Gauss maps converge smoothly. In the original labels the trajectories have finite length
and converge uniformly to an embedding of the limiting hypersurface. -/
theorem theorem_3_2_motion_smooth (E : ExtendedSpeed .reciprocal F f G Ω)
    (M : ParabolicCurvature.Evolution.MatrixSpeed F (fun y => -y⁻¹)) (hF : Assumption31i F) (hi : Assumption31ii F)
    (hp : EuclideanData P a b) (hf : Agrees f P a b) :
    ∃ W : EuclideanMotion F f a b,
      (∀ Z : EuclideanMotion F f a b, ∀ t ∈ Ici 0,
        W.ν t = Z.ν t ∧ ∀ y : Directions n, W.X t y.val = Z.X t y.val) ∧
      (∀ y : Directions n, IntegrableOn (fun t => dt W.X t y.val) (Ioi 0)) ∧
      ∃ (S : EuclideanSurface n) (v : Ambient n → ℝ) (Y : Directions n → Ambient n),
        Converges W.s v ∧ (∀ x, S.s x = v x.val) ∧
        (∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (W.B t).gauss)
          (iteratedFDeriv ℝ m S.X) atTop (Metric.sphere (0 : Ambient n) 1)) ∧
        IsClosedEmbedding Y ∧ range Y = range (fun x : Directions n => S.X x.val) ∧
        TendstoUniformly (fun t (y : Directions n) => W.X t y.val) Y atTop ∧
        ∀ x, S.s x ∈ Icc a b ∧ ‖S.X x.val‖ ∈ Icc a b ∧
          F (S.κ x) = f (S.s x,S.X x.val,x.val) ∧
          F (S.κ x) = (P (S.s x,S.X x.val,x.val))⁻¹ := by
  have B := barriers_of_agrees hp hf
  have A := (reciprocal_realization E M hF hp hf).control hF hi hp
  obtain ⟨u,v,hu,H,_,hv,hs⟩ := flow_of_control E hF hi.inverse_concave B A
  obtain ⟨K,hK,hk⟩ := support_model hs.1
    (fun x => E.spectral.strict (hs.2 x).1)
  subst v
  obtain ⟨Z,hunique,h₀,Y,hY,hR,hlim⟩ := normal_of_control E hF B A H hu hk hv
  obtain ⟨W,hw,hX,hν⟩ := exists_motion E hF B H hu Z (fun y => (h₀ y).1)
  have hw' : Converges W.s K.s := hw.symm ▸ hv
  refine ⟨W,?_,?_,fromSupport K hk,K.s,Y,hw',fromSupport_s K hk,
    W.gauss_convergence hw' K.smooth,hY,hR,?_,?_⟩
  · intro U t ht
    rw [hX,hν]
    exact hunique U.s (U.global E) U.initial_support (U.normal E) t ht
  · rw [hX]
    exact fun y => (h₀ y).2
  · rw [hX]
    exact hlim
  intro x
  have hh := limit_height E hF B H hu hv x
  rw [data_position] at hh
  have he := (hs.2 x).2
  rw [E.spectral.represents.value _ (hs.2 x).1 _ (data_radii _ hk x),
    Law.zero,data_position] at he
  rw [fromSupport_s]
  exact ⟨hh.1,hh.2,he,he.trans (hf _ hh.1 _ hh.2 x)⟩

/-- Theorem 3.2 in Euclidean space. The support functions converge
smoothly. In the original labels the trajectories have finite length
and converge uniformly to an embedding of the limiting hypersurface. -/
theorem theorem_3_2_motion (E : ExtendedSpeed .reciprocal F f G Ω)
    (M : ParabolicCurvature.Evolution.MatrixSpeed F (fun y => -y⁻¹)) (hF : Assumption31i F) (hi : Assumption31ii F)
    (hp : EuclideanData P a b) (hf : Agrees f P a b) :
    ∃ W : EuclideanMotion F f a b,
      (∀ Z : EuclideanMotion F f a b, ∀ t ∈ Ici 0,
        W.ν t = Z.ν t ∧ ∀ y : Directions n, W.X t y.val = Z.X t y.val) ∧
      (∀ y : Directions n, IntegrableOn (fun t => dt W.X t y.val) (Ioi 0)) ∧
      ∃ (S : EuclideanSurface n) (v : Ambient n → ℝ) (Y : Directions n → Ambient n),
        Converges W.s v ∧ (∀ x, S.s x = v x.val) ∧
        IsClosedEmbedding Y ∧ range Y = range (fun x : Directions n => S.X x.val) ∧
        TendstoUniformly (fun t (y : Directions n) => W.X t y.val) Y atTop ∧
        ∀ x, S.s x ∈ Icc a b ∧ ‖S.X x.val‖ ∈ Icc a b ∧
          F (S.κ x) = f (S.s x,S.X x.val,x.val) ∧
          F (S.κ x) = (P (S.s x,S.X x.val,x.val))⁻¹ := by
  obtain ⟨W,hU,hl,S,v,Y,hv,hS,_,he,hr,hu,h⟩ := theorem_3_2_motion_smooth E M hF hi hp hf
  exact ⟨W,hU,hl,S,v,Y,hv,hS,he,hr,hu,h⟩

end ParabolicCurvature.Analysis
