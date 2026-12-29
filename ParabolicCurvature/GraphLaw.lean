import ParabolicCurvature.MotionLift
import ParabolicCurvature.GraphFrame
import ParabolicCurvature.GraphTangent
import ParabolicCurvature.MatrixSpeed

/-! # The speed in normal coordinates over the tangent space -/
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open scoped RealInnerProductSpace
namespace Analysis
open ParabolicCurvature.Evolution

variable {n : ℕ} {a b T t : ℝ} {F : (Fin n → ℝ) → ℝ} {f φ : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {x : Directions n}
    {L : Law} {u : ℝ → Ambient n → ℝ} {Φ : ℝ → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 850000

structure ChartLaw (L : Law) (f φ : PrescribedData n) (Φ : ℝ → ℝ) (a b : ℝ) : Prop where
  smooth : ∀ p ∈ rangeSet n a b, ContDiffAt ℝ ∞ φ p
  degree : ∀ s y, ∀ z : Directions n, ∀ r : ℝ, 0 < r → φ (s,y,r • z.val) = φ (s,y,z.val)
  speed : ∀ p ∈ rangeSet n a b, ∀ r : ℝ, L.speed r (f p) = φ p - Φ r

theorem extended_model (E : ExtendedSpeed L F f G Ω)
    (H : Flow G Ω (Icc 0 T) u) (r : ℝ) (hr : r ∈ Icc 0 T) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.s = u r ∧ B.Strict :=
  support_model (H.smooth hr) fun z => E.spectral.strict (H.eqn r hr z).1

open InnerProductSpace
namespace GraphPatch

variable (P : GraphPatch G u t x) (B : WeakLimit.Support (Ambient n) n)

def radial : (P.chart B).Radial where
  b := 0
  pole := 0
  μ := 0
  sign h := (h rfl).elim
  tangent h := (h rfl).elim

theorem args_eq {y : PatchSpace n} (z : Directions n) (hn : P.N y = z.val)
    (hi : P.X y = LabelFlow.G u (sliceTime t y.1) (P.N y)) :
    args (P.radial B) y = (u (sliceTime t y.1) z.val,
      position (data (u (sliceTime t y.1)) z.val), z.val) := by
  have he (r : ℝ) : LabelFlow.G u r z.val = position (data (u r) z.val) := by
    have hr (M : Ambient n →L[ℝ] ℝ) : Newton.raise M = (toDual ℝ (Ambient n)).symm M := by
      refine ext_inner_left ℝ fun v => ?_
      rw [Newton.raise_inner,real_inner_comm,toDual_symm_apply]
    rw [position_data]
    simp only [data,slope,Short.state,Short.projection_apply,Short.raiseL_apply,
      Newton.project,Newton.raise_inner,LabelFlow.G,LabelFlow.inverseGauss]
    rw [hr]
  have ht : (P.radial B).theta y = 1 := ite_eq_left rfl
  unfold args Chart.Radial.s Chart.Radial.W
  rw [ht]
  change (1 * ⟪(0 : Ambient n) + (1:ℝ) • P.X y,P.N y⟫,P.X y,P.N y) = _
  rw [hi,hn,one_smul,zero_add,one_mul,LabelFlow.gauss_inner,he]

theorem args_center :
    args (P.radial B) (t,0) = (u t x.val,position (data (u t) x.val),x.val) := by
  rw [P.args_eq B x P.center P.image.self_of_nhds,slice_self]

theorem args_mem (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (h : Barriers f a b) (H : Flow G Ω (Icc 0 T) u) (h₀ : u 0 = fun _ => a)
    (ht : t ∈ Icc 0 T) : args (P.radial B) (t,0) ∈ rangeSet n a b := by
  rw [P.args_center]
  have hb := height_bounds E hF h H h₀ ht x
  exact ⟨hb.1,hb.2,x.prop⟩

def datum (A : ChartLaw L f φ Φ a b) (hm : args (P.radial B) (t,0) ∈ rangeSet n a b) :
    Datum (P.radial B) where
  φ := φ
  smooth := A.smooth _ hm
  degreeX h := (h rfl).elim
  degreeN := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 from one_pos)] with r hr
    change φ (_,_,r • P.N (t,0)) = φ (_,_,P.N (t,0))
    rw [P.center,A.degree _ _ x r hr]

theorem motion_law (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (h : Barriers f a b) (H : Flow G Ω (Icc 0 T) u) (h₀ : u 0 = fun _ => a)
    (ht : t ∈ Ioo 0 T) (A : ChartLaw L f φ Φ a b)
    (heB : B.s = u t) (hsB : B.Strict) (hd : (P.chart B).Frame) (k : Curvature (P.chart B))
    (hk : k.Φ = Φ) (hm : MixedSpectral k.F F)
    (ha : args (P.radial B) (t,0) ∈ rangeSet n a b) :
    (P.chart B).Motion (velocity (P.datum B A ha) k) := by
  refine ⟨hd,((P.datum B A ha).reg hd).sub (k.speed_reg hd),?_⟩
  have hc : ∀ᶠ y : PatchSpace n in 𝓝 (t,0), y.1 ∈ Ioo 0 T :=
    (continuous_fst.tendsto _).eventually (Ioo_mem_nhds ht.1 ht.2)
  change D (1,0) P.X =ᶠ[𝓝 (t,0)] fun y => (1:ℝ) • (velocity (P.datum B A ha) k y • P.N y)
  filter_upwards [P.motion ht.1,P.unit,P.image,hc,P.change B heB hsB] with y hv hn hi hy hR
  let z : Directions n := ⟨P.N y,by rw [Metric.mem_sphere,dist_zero_right]; exact hn⟩
  have hz : P.N y = z.val := rfl
  have hy' : y.1 ∈ Icc 0 T := Ioo_subset_Icc_self hy
  obtain ⟨C,he,hs⟩ := extended_model E H _ hy'
  have heq : sliceTime t y.1 = y.1 := ite_eq_right ht.1.ne'
  obtain ⟨R,hR₁,hR₂,_⟩ := hR z hz C (by rw [heq,he]) hs
  have hk' : k.value y = F (fun i => (C.radii z i)⁻¹) :=
    hm _ (fun i => inv_pos.mpr (hs z i)) _ R hR₁ hR₂
  have he' := data_radii C hs z
  rw [he] at he'
  have hh := height_bounds E hF h H h₀ hy' z
  have hp : (u y.1 z.val,position (data (u y.1) z.val),z.val) ∈ rangeSet n a b :=
    ⟨hh.1,hh.2,z.prop⟩
  rw [hv,one_smul,hz,E.spectral.represents.value _ (H.eqn _ hy' z).1 _ he']
  change L.speed _ (f (u y.1 z.val,position (data (u y.1) z.val),z.val)) • z.val =
    (φ (args (P.radial B) y) - k.Φ (k.value y)) • z.val
  rw [A.speed _ hp, P.args_eq B z hz hi,heq,hk,hk']

end GraphPatch
end Analysis
end ParabolicCurvature
