import ParabolicCurvature.GraphPast
import ParabolicCurvature.GraphTimed
import ParabolicCurvature.GraphCoordinates
import ParabolicCurvature.OrderedRadii

/-! # The compact time cylinder of the Euclidean motion -/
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

theorem models_near (E : ExtendedSpeed L F f G Ω)
    (H : Flow G Ω (Icc 0 T) u) (ht : t ∈ Ico 0 T) :
    ∀ᶠ y in 𝓝 (t,(0 : Ambient n)), ∃ C : WeakLimit.Support (Ambient n) n,
      C.s = u (sliceTime t y.1) ∧ C.Strict := by
  by_cases he : t = 0
  · exact Eventually.of_forall fun y => extended_model E H _ (by
      simp only [sliceTime,he,ite_true]
      exact ⟨le_rfl, ht.1.trans ht.2.le⟩)
  have hc : ∀ᶠ y : PatchSpace n in 𝓝 (t,0), y.1 ∈ Ioo 0 T :=
    (continuous_fst.tendsto _).eventually (Ioo_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm he)) ht.2)
  exact hc.mono fun y hy => extended_model E H _ (by
    rw [sliceTime,ite_eq_right he]; exact Ioo_subset_Icc_self hy)

theorem graph_charts (E : ExtendedSpeed L F f G Ω) (hF : Assumption31i F)
    (h : Barriers f a b) (A : ChartLaw L f φ Φ a b) (M : MatrixSpeed F Φ)
    (hT : 0 < T) (H : Flow G Ω (Icc 0 T) u) (h₀ : u 0 = fun _ => a) (ht : t ∈ Ioo 0 T) :
    ∃ S : MotionCharts n t F, InGaussCoordinates S u ∧
      (∀ x, (S.datum x).φ = φ) ∧ (∀ x, (S.speed x).Φ = Φ) := by
  have H' : Flow G Ω (Icc 0 t) u :=
    H.restrict (Icc_subset_Icc_right ht.2.le) (fun _ _ => rfl)
  obtain ⟨N⟩ := H.normal_motion hT E.domain E.smooth (extended_model E H)
  choose B he hs using fun r : Icc (0:ℝ) t => extended_model E H' r r.prop
  have hi (x : Cylinder n t) : (x.1:ℝ) ∈ Ico 0 T :=
    ⟨x.1.prop.1,x.1.prop.2.trans_lt ht.2⟩
  let P (x : Cylinder n t) := (N.graph_patch_of_motion x.1 (hi x) x.2).some
  let c (x : Cylinder n t) := (P x).chart (B x.1)
  have hf (x : Cylinder n t) : (c x).Frame :=
    (P x).frame _ (he _) (hs _) (models_near E H (hi x))
  have hk (x : Cylinder n t) : (c x).κ ∈ gammaPlus n :=
    fun i => inv_pos.mpr (hs x.1 x.2 i)
  choose k hΦ hsp hm using fun x => M (c x) (hf x) (hk x)
  have hc : Continuous (fun x : Cylinder n t => (c x).κ) := by
    exact continuous_pi fun i =>
      ((continuous_apply i).comp (radii_continuous H' B he hs)).inv₀ (fun x => (hs _ x.2 i).ne')
  let d (x : Cylinder n t) := (P x).datum (B x.1) A
    ((P x).args_mem _ E hF h H' h₀ x.1.prop)
  let initial : Set (Cylinder n t) := {x | (x.1:ℝ) = 0}
  have hp (x : Cylinder n t) (hx : x ∉ initial) : 0 < (x.1:ℝ) :=
    lt_of_le_of_ne x.1.prop.1 (Ne.symm (show (x.1:ℝ) ≠ 0 from hx))
  have hv (x : Cylinder n t) (hx : x ∉ initial) : (c x).Motion (velocity (d x) (k x)) :=
    (P x).motion_law _ E hF h H h₀ ⟨hp x hx,(hi x).2⟩ A (he _) (hs _)
      (hf x) (k x) (hΦ x) (hm x) _
  obtain ⟨patch,hpatch⟩ := exists_patch B he hs P k hm
  let S : MotionCharts n t F := {
    chart := c
    radial := fun x => (P x).radial (B x.1)
    datum := d
    speed := k
    inv := fun x => (P x).inv (B x.1)
    frame := hf
    initial := initial
    motion := hv
    inverse := fun x => (P x).inverse _ (he _) (hs _) (models_near E H (hi x))
    spectral := hsp
    convex := hk
    continuous := hc
    radial_cont := by
      have hh (x : Cylinder n t) : ((P x).radial (B x.1)).theta (c x).z = 1 := ite_eq_left rfl
      simp only [hh]
      exact continuous_const
    patch := patch
    compatible := by
      intro x hx
      have hh := hpatch x (hp x hx)
      have ht' (z : Cylinder n t) (y : PatchSpace n) :
          ((P z).radial (B z.1)).theta y = 1 := ite_eq_left rfl
      refine ⟨hh.1.mono fun r hr => ⟨hr.2.2.2.2.1,?_,hr.2.2.2.2.2⟩,fun i =>
        (hh.2 i).mono fun r hr => ⟨hr.2.2.2.2.1,?_,hr.2.2.2.2.2⟩⟩ <;> rw [ht',ht']
  }
  refine ⟨S,⟨fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl,fun _ => rfl,fun _ hx => hx,
    fun x => (P x).center,?_,?_,?_,?_⟩,fun _ => rfl,hΦ⟩
  · intro x
    exact congrArg Prod.fst ((P x).args_center (B x.1))
  · intro x
    exact congrArg (fun z => z.2.1) ((P x).args_center (B x.1))
  · intro x
    change PrincipalRadii _ x.2 (fun i => ((B x.1).radii x.2 i)⁻¹⁻¹)
    simp only [inv_inv,← he x.1]
    exact ⟨hs _ _,(B x.1).principal _⟩

  · have ha : Continuous (fun x => args (S.radial x) (S.chart x).z) := by
      have hpos : Continuous (position (n:=n)) := by unfold position; fun_prop
      refine (H'.dataContinuous.fst.snd.fst.prodMk ((hpos.comp H'.dataContinuous).prodMk
        H'.dataContinuous.fst.fst)).congr ?_
      intro x
      exact ((P x).args_center (B x.1)).symm
    obtain ⟨hvel,hpot⟩ := slab_speed_continuous (φ:=φ) S hF (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) hΦ ha
    refine ⟨⟨fun x => (P x).clock (B x.1),fun x => x.1,continuous_subtypeVal.comp continuous_fst,
      fun _ => rfl,hvel,hpot,?_⟩⟩
    intro x hx
    have hh := hpatch x (hp x hx)
    have hspeed (y : PatchSpace n) (hy : y.1 = ((patch x y).1 : ℝ))
        (hn : (P x).N y = (patch x y).2.val)
        (hi : (P x).X y = LabelFlow.G u (sliceTime x.1 y.1) ((P x).N y))
        (hk : (k x).value y = F (S.κ (patch x y))) :
        velocity (d x) (k x) y = S.speedValue (patch x y) := by
      have arg := (P x).args_eq (B x.1) _ hn hi
      rw [sliceTime,ite_eq_right (hp x hx).ne',hy] at arg
      let z := patch x y
      have heq : args ((P x).radial (B x.1)) y = args ((P z).radial (B z.1)) (z.1,0) :=
        arg.trans ((P z).args_center (B z.1)).symm
      change φ (args ((P x).radial (B x.1)) y) - (k x).Φ ((k x).value y) =
        φ (args ((P z).radial (B z.1)) (z.1,0)) - (k z).Φ ((k z).value (z.1,0))
      have hval : (k z).value (z.1,0) = F (S.κ z) := S.value z
      rw [heq,hΦ,hΦ,hk,hval]
    exact ⟨hh.1.mono fun _ hr => ⟨hr.1,hspeed _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1⟩,
      fun i => (hh.2 i).mono fun _ hr =>
        ⟨hr.1,hspeed _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1⟩⟩

end Analysis
end ParabolicCurvature
