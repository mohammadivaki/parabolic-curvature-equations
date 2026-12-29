import ParabolicCurvature.PolarSourceExtension
import ParabolicCurvature.Spherical

/-! # The prescribed functions in the three polar models -/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Analysis.Polar

open InnerProductSpace Real RoundSphere ParabolicCurvature.Evolution

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable {n : ℕ} {a b : ℝ} {m : CurvedLaw} {s : Ambient n → ℝ}
    {x : Directions n} {Z : Geometry n m a b} {h k : Ambient n}

variable {z : Point n} {J : Set ℝ} {F : (Fin n → ℝ) → ℝ}
    {f : SphericalDatum n} {g : Point n → ℝ}

def spherePairs (n : ℕ) (a b : ℝ) :=
  RoundSphere.annulus n a b ×ˢ sphere (0:Ambient (n+1)) 1

def hyperbolicPairs (n : ℕ) (a b : ℝ) :=
  HyperbolicMotion.annulus n a b ×ˢ {ν : Ambient (n+1) | quad (-1) ν ν = 1}

def deSitterPairs (n : ℕ) (a b : ℝ) :=
  DeSitterMotion.annulus n a b ×ˢ {ν : Ambient (n+1) | quad (-1) ν ν = -1 ∧ 0 < axial ν}

theorem spherePairs_closed (n : ℕ) (a b : ℝ) : IsClosed (spherePairs n a b) := by
  have hc : Continuous (fun X : Ambient (n+1) => ⟪(pole n).val,X⟫) := by fun_prop
  exact ((isClosed_eq continuous_norm continuous_const).inter
    (isClosed_Icc.preimage hc)).prod isClosed_sphere

theorem hyperbolicPairs_closed (n : ℕ) (a b : ℝ) : IsClosed (hyperbolicPairs n a b) := by
  have hc : Continuous (fun X : Ambient (n+1) => quad (-1) X X) := by
    unfold quad axial
    fun_prop
  exact (HyperbolicMotion.compact n a b).isClosed.prod (isClosed_eq hc continuous_const)

theorem deSitterPairs_closed (n : ℕ) (a b : ℝ) : IsClosed (deSitterPairs n a b) := by
  have hc : Continuous (fun X : Ambient (n+1) => quad (-1) X X) := by
    unfold quad axial
    fun_prop
  have ha : Continuous (fun X : Ambient (n+1) => axial X) := by unfold axial; fun_prop
  have he : {ν : Ambient (n+1) | quad (-1) ν ν = -1 ∧ 0 < axial ν} =
      {ν : Ambient (n+1) | quad (-1) ν ν = -1 ∧ 0 ≤ axial ν} := by
    ext ν
    refine ⟨fun h => ⟨h.1,h.2.le⟩,fun h => ⟨h.1,lt_of_le_of_ne h.2 fun hv => ?_⟩⟩
    have hu := h.1
    rw [quad,← hv,mul_zero,add_zero] at hu
    have hnn : 0 ≤ ⟪ν,ν⟫ := real_inner_self_nonneg
    linarith only [hu,hnn]
  rw [deSitterPairs,he]
  exact (DeSitterMotion.compact_annulus n a b).isClosed.prod
    ((isClosed_eq hc continuous_const).inter (isClosed_le continuous_const ha))

theorem sphere_source (hp : SphericalData F f a b)
    (hs : SmoothRepresentative (spherePairs n a b) f) (W : Warping sin cos J) :
    ∃ g, SourceRealization (spherical n hp.inner hp.outer) J f g := by
  let Z := spherical n hp.inner hp.outer
  have W' : Warping Z.θ cos J := W
  refine (spherical_quadric hp.inner hp.outer).source W' hs (spherePairs_closed n a b)
    (fun p h => hp.positive _ h.1 _ h.2.1 ⟨_,h.2.2⟩) ?_
  intro z hz hu hr
  let x : Directions n := ⟨z.1.1,mem_sphere_zero_iff_norm.mpr hu⟩
  refine ⟨spherical_annulus hp.inner hp.outer (fun _ => z.1.2.1) x hr,?_⟩
  have hn : quad 1 (Z.jetNormal z) (Z.jetNormal z) = 1 :=
    Geometry.jetNormal_unit W' hz hu hr
  change Z.jetNormal z ∈ sphere (0:Ambient (n+1)) 1
  rw [mem_sphere_zero_iff_norm,← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
  simpa [quad,real_inner_self_eq_norm_sq] using hn

theorem hyperbolic_source (hp : HyperbolicData F f a b)
    (hs : SmoothRepresentative (hyperbolicPairs n a b) f) (W : Warping sinh cosh J) :
    ∃ g, SourceRealization (hyperbolic n hp.inner b) J f g := by
  let Z := hyperbolic n hp.inner b
  have W' : Warping Z.θ cosh J := W
  refine (hyperbolic_quadric hp.inner b).source W' hs (hyperbolicPairs_closed n a b)
    (fun p h => hp.positive _ h.1 _ h.2.1 _ h.2.2) ?_
  intro z hz hu hr
  let x : Directions n := ⟨z.1.1,mem_sphere_zero_iff_norm.mpr hu⟩
  exact ⟨hyperbolic_annulus hp.inner b (fun _ => z.1.2.1) x hr,
    Geometry.jetNormal_unit W' hz hu hr⟩

theorem lorentzian_jet_axial (hm : m.σ = -1) (a b : ℝ) (z : Point n) :
    axial ((lorentzian n m hm a b).jetNormal z) =
      cosh z.1.2.1 * (tilt m cosh z)⁻¹ := by
  rw [Geometry.jetNormal,(lorentzian_quadric hm a b).chart]
  change axial (fderiv ℝ (surface cosh sinh) (z.1.2.1,z.1.1)
    ((tilt m cosh z)⁻¹,(-m.σ / (tilt m cosh z * cosh z.1.2.1^2)) • tangential z)) = _
  rw [surface_derivative contDiff_cosh contDiff_sinh]
  simp [axial,inner_add_right,real_inner_smul_right,orthogonal,Real.deriv_sinh,mul_comm]

theorem deSitter_source (hp : DeSitterData F f a b)
    (hs : SmoothRepresentative (deSitterPairs n a b) f) (W : Warping cosh sinh J) :
    ∃ g, SourceRealization (deSitter n a b) J f g := by
  let Z := deSitter n a b
  have W' : Warping Z.θ sinh J := W
  refine (lorentzian_quadric (m:=.deSitter) rfl a b).source W' hs (deSitterPairs_closed n a b)
    (fun p h => hp.positive _ h.1 _ h.2.1 _ h.2.2.1 h.2.2.2) ?_
  intro z hz hu hr
  let x : Directions n := ⟨z.1.1,mem_sphere_zero_iff_norm.mpr hu⟩
  refine ⟨lorentzian_annulus (m:=.deSitter) rfl a b (fun _ => z.1.2.1) x hr,
    Geometry.jetNormal_unit W' hz hu hr,?_⟩
  change 0 < axial ((lorentzian n .deSitter rfl a b).jetNormal z)
  exact (Geometry.jetArgs_pos W' hz).trans_eq (lorentzian_jet_axial (m:=.deSitter) rfl a b z).symm

/-- For Corollary 3.6 the homogeneous extension of the directional datum
supplies a smooth representative for every positive support. -/
theorem spherePower_smooth {φ : Ambient (n+1) → ℝ} (hφ : PositiveSmooth φ) (c q a b : ℝ) :
    SmoothRepresentative (spherePairs n a b) (sphericalPower c q φ) := by
  let U : Set (Args (Ambient (n+1))) := {p | 0 < p.1 ∧ p.2.2 ≠ 0}
  have hu : IsOpen U := by
    have hu' : IsOpen {p : Args (Ambient (n+1)) | 0 < p.1} :=
      isOpen_lt continuous_const continuous_fst
    have hv : IsOpen {p : Args (Ambient (n+1)) | p.2.2 ≠ 0} :=
      isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const
    exact hu'.inter hv
  have hi : Ioi (0:ℝ) ×ˢ spherePairs n a b ⊆ U := by
    intro p hp
    have hh := mem_sphere_zero_iff_norm.mp hp.2.2
    exact ⟨hp.1,norm_ne_zero_iff.mp (by rw [hh]; exact one_ne_zero)⟩
  let G : SphericalDatum n := fun p => c * p.1 ^ (1-q) * φ (angle p.2.2)
  refine ⟨G,U,hu,hi,?_,?_⟩
  · intro p hp
    have ht : ContDiffAt ℝ ∞ (fun p : Args (Ambient (n+1)) => angle p.2.2) p :=
      (angle_smooth hp.2).comp (f:=fun y => y.2.2) p (contDiffAt_snd.comp p contDiffAt_snd)
    have hν : ContDiffAt ℝ ∞ φ (angle p.2.2) :=
      hφ.smooth ⟨_,angle_unit hp.2⟩
    have hw : ContDiffAt ℝ ∞ (fun p : Args (Ambient (n+1)) => p.1 ^ (1-q)) p :=
      contDiffAt_fst.rpow_const_of_ne hp.1.ne'
    have hφ' : ContDiffAt ℝ ∞ (fun p : Args (Ambient (n+1)) => φ (angle p.2.2)) p :=
      hν.comp (f:=fun y : Args (Ambient (n+1)) => angle y.2.2) p ht
    have hG : ContDiffAt ℝ ∞ G p := ((contDiffAt_const (c:=c)).mul hw).mul hφ'
    exact hG.contDiffWithinAt
  intro p hp
  have hh := mem_sphere_zero_iff_norm.mp hp.2.2
  simp [G,sphericalPower,angle,hh]

end ParabolicCurvature.Analysis.Polar
