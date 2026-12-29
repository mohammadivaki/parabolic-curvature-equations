import ParabolicCurvature.HeightBounds

/-! # The domain of positive support jets -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature

namespace Analysis

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {f : PrescribedData n}
    {G : Point n → ℝ} {Ω : Set (Point n)} {L : Law}
    {z : Point n} {r : Fin n → ℝ} {e : Fin n → Ambient n}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

variable {k : ℕ}

def rootDomain (n : ℕ) : Set (Point n) := {z | z.1.1 ≠ 0 ∧ StrictJet z}

theorem rootDomain_contains (n : ℕ) : ContainsStrict (rootDomain n) :=
  fun z hz hs ↦ ⟨norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero),hs⟩

theorem rootDomain_open (n : ℕ) : IsOpen (rootDomain n) := by
  let S := {p : Point n × Directions n | ⟪p.1.1.1,p.2.val⟫ = 0 ∧
    ⟪p.2.val,p.1.1.2.2 p.2.val⟫ ≤ 0}
  have hs : IsClosed S :=
    (isClosed_eq (by fun_prop : Continuous (fun p : Point n × Directions n ↦ ⟪p.1.1.1,p.2.val⟫)) continuous_const).inter
      (isClosed_le (by fun_prop : Continuous (fun p : Point n × Directions n ↦ ⟪p.2.val,p.1.1.2.2 p.2.val⟫)) continuous_const)
  have he : rootDomain n = {z : Point n | z.1.1 ≠ 0} ∩
      {z : Point n | 0 < z.1.2.1} ∩ (Prod.fst '' S)ᶜ := by
    ext z
    constructor
    · rintro ⟨hn,hp,h⟩
      refine ⟨⟨hn,hp⟩,?_⟩
      rintro ⟨⟨x,v⟩,⟨hv,hle⟩,rfl⟩
      exact (h v hv).not_ge hle
    rintro ⟨⟨hn,hp⟩,h⟩
    exact ⟨hn,hp,fun v hv ↦ lt_of_not_ge (fun hle ↦ h ⟨(z,v),⟨hv,hle⟩,rfl⟩)⟩
  rw [he]
  exact ((isOpen_ne_fun (by fun_prop) continuous_const).inter (isOpen_lt continuous_const
    (by fun_prop))).inter (isClosedMap_fst_of_compactSpace S hs).isOpen_compl

theorem root_normal_unit (hz : z ∈ rootDomain n) : ‖unitNormal z‖ = 1 := by
  simp [unitNormal,norm_smul,hz.1]

theorem root_position_smooth (hz : z ∈ rootDomain n) : ContDiffAt ℝ ∞ position z := by
  have hh : ContDiffAt ℝ ∞ (fun w : Point n ↦ ‖w.1.1‖^2) z :=
    ((contDiffAt_norm ℝ hz.1).comp z contDiffAt_fst.fst).pow 2
  exact (contDiffAt_fst.snd.fst.smul contDiffAt_fst.fst).add
    ((hh.smul contDiffAt_snd).sub
      ((contDiffAt_fst.fst.inner ℝ contDiffAt_snd).smul contDiffAt_fst.fst))

theorem root_normal_smooth (hz : z ∈ rootDomain n) : ContDiffAt ℝ ∞ unitNormal z :=
  (angle_smooth hz.1).comp (f:=fun y : Point n ↦ y.1.1) z contDiffAt_fst.fst

end Analysis

end ParabolicCurvature
