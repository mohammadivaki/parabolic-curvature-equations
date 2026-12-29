import ParabolicCurvature.PolarSource
import ParabolicCurvature.DeSitterCoordinates

/-! # The prescribed power of the support in de Sitter space -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}

variable {m : CurvedLaw} {w d : ℝ → ℝ} {J : Set ℝ} {f : Point n → ℝ}
open LabelFlow Continuation Space

open Real RoundSphere ParabolicCurvature.Evolution
variable {a b c q : ℝ} {ψ : Ambient (n+1) → ℝ}

theorem cosh_warping : Warping cosh sinh (Ioi 0) :=
  ⟨isOpen_Ioi,convex_Ioi _,fun r hr => ⟨cosh_pos r,sinh_pos_iff.mpr hr⟩,
    fun _ _ => ⟨contDiff_cosh.contDiffAt,contDiff_sinh.contDiffAt⟩⟩

theorem sinh_warping : Warping sinh cosh (Ioi 0) :=
  ⟨isOpen_Ioi,convex_Ioi _,fun r hr => ⟨sinh_pos_iff.mpr hr,cosh_pos r⟩,
    fun _ _ => ⟨contDiff_sinh.contDiffAt,contDiff_cosh.contDiffAt⟩⟩

theorem sin_warping : Warping sin cos (Ioo 0 (π/2)) :=
  ⟨isOpen_Ioo,convex_Ioo _ _,fun _ hr => ⟨sin_pos_of_pos_of_lt_pi hr.1 (hr.2.trans
    (by linarith [Real.pi_pos])),cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hr.1],hr.2⟩⟩,
    fun _ _ => ⟨contDiff_sin.contDiffAt,contDiff_cos.contDiffAt⟩⟩

def unitJet (z : Point n) : Point n := ((unitNormal z,z.1.2),tangential z)

theorem unitJet_norm (hx : z.1.1 ≠ 0) : ‖(unitJet z).1.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (angle_unit hx)

theorem unitJet_base (hz : z ∈ base m w J n) : unitJet z ∈ base m w J n := by
  have hn := unitJet_norm hz.1
  have ht := tangential_eq hn (by
    change ⟪‖z.1.1‖⁻¹ • z.1.1,tangential z⟫ = 0
    rw [real_inner_smul_left,tangential_orthogonal,mul_zero])
  refine ⟨norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero),hz.2.1,?_⟩
  rw [den,ht]
  exact hz.2.2

theorem unitJet_smooth (hx : z.1.1 ≠ 0) : ContDiffAt ℝ ∞ unitJet z :=
  (((angle_smooth hx).comp (f:=fun y : Point n => y.1.1) z contDiffAt_fst.fst).prodMk
    contDiffAt_fst.snd).prodMk tangent_smooth.contDiffAt

theorem unitJet_eq (hx : ‖z.1.1‖ = 1) (ht : tangential z = z.2) : unitJet z = z := by
  simp [unitJet,unitNormal,hx,ht]

abbrev powerZ (n : ℕ) := deSitterPower n 0 0

def powerSource (ψ : Ambient (n+1) → ℝ) (q c : ℝ) (z : Point n) :=
  c * (cosh z.1.2.1 / tilt .deSitterPower cosh z) ^ (1-q) *
    ψ ((powerZ n).jetNormal (unitJet z))

theorem powerNormal_mem (hz : z ∈ base .deSitterPower cosh (Ioi 0) n) :
    (powerZ n).jetNormal (unitJet z) ∈ futureUnit n := by
  have hu := unitJet_base hz
  have hv := tilt_pos cosh_warping hu
  let r := (unitJet z).1.2.1
  refine ⟨Geometry.jetNormal_unit (Z:=deSitterPower n r r) cosh_warping hu
    (unitJet_norm hz.1) (Set.left_mem_Icc.mpr le_rfl),?_⟩
  rw [Geometry.jetNormal,show (powerZ n).chart = surface cosh sinh from rfl,
    surface_derivative contDiff_cosh contDiff_sinh,Real.deriv_sinh]
  simp only [axial,inner_add_right,real_inner_smul_right,orthogonal,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one,zero_add]
  exact mul_pos (inv_pos.mpr hv) (cosh_pos _)

theorem power_source (hψ : HyperbolicTest ψ q) (hc : 0 < c) :
    RadialSource .deSitterPower cosh (Ioi 0) (powerSource ψ q c) := by
  constructor
  · intro z hz
    exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos
      (div_pos (cosh_pos _) (tilt_pos cosh_warping hz)) _)) (hψ.positive _ (powerNormal_mem hz))
  · intro z hz
    have hu := unitJet_base hz
    have hn := ((lorentzian_quadric (n:=n) (m:=.deSitterPower) rfl 0 0).jetArgs_smooth
      cosh_warping hu).snd.snd.comp z (unitJet_smooth hz.1)
    have hv := (height_smooth cosh_warping hz.2.1).1.div (tilt_smooth cosh_warping hz)
      (tilt_pos cosh_warping hz).ne'
    have hh : ContDiffAt ℝ ∞ (fun z : Point n =>
        (cosh z.1.2.1 / tilt .deSitterPower cosh z) ^ (1-q)) z :=
      hv.rpow_const_of_ne (div_pos (cosh_pos _) (tilt_pos cosh_warping hz)).ne'
    exact (contDiffAt_const.mul hh).mul ((hψ.smooth _ (powerNormal_mem hz)).comp z hn)
  · intros
    rfl

theorem power_critical (h : Assumption31i F) (hψ : HyperbolicTest ψ q)
    (hc : 0 < c) (ha : 0 < a) (b : ℝ) :
    (radial h cosh_warping (power_source hψ hc)).PowerGeometry ψ q a b c := by
  apply radial_critical h cosh_warping (power_source hψ hc) (fun _ hr => ha.trans_le hr.1)
  intro z hz hx hp hr
  have ht := unitJet_eq hx (tangential_eq hx (by rw [hp,inner_zero_right]))
  have hn : (powerZ n).jetNormal z = HyperbolicMotion.point z.1.2.1 z.1.1 := by
    have e := congrArg (fun t => t.2.2)
      (Geometry.jetArgs_zero (deSitterPower n a b) hp hr)
    change (powerZ n).jetNormal z = (powerZ n).radial z.1.2.1 z.1.1 at e
    rw [e,Geometry.radial,show (powerZ n).chart = surface cosh sinh from rfl,
      surface_derivative contDiff_cosh contDiff_sinh,Real.deriv_cosh,Real.deriv_sinh]
    simp [HyperbolicMotion.point]
  rw [powerSource,ht,hn,(flat_tilt .deSitterPower cosh_warping hz.2.1 hp).1,div_one]

theorem power_datum (a b : ℝ) (ψ : Ambient (n+1) → ℝ) (q c : ℝ)
    (s : Ambient n → ℝ) (x : Directions n) :
    powerSource ψ q c (data s x.val) =
      c * (cosh (s x.val) / tilt .deSitterPower cosh (data s x.val)) ^ (1-q) *
        ψ ((deSitterPower n a b).normal s x.val) := by
  have ht := unitJet_eq (z:=data s x.val) (by exact unit_norm x) (tangential_data s x)
  have he : (powerZ n).jetNormal (data s x.val) = (deSitterPower n a b).normal s x.val :=
    congrArg (fun t => t.2.2) (Geometry.jetArgs_data (deSitterPower n a b) s x)
  rw [powerSource,ht,he]
  rfl

end ParabolicCurvature.Analysis.Polar
