import ParabolicCurvature.QuadExtension

/-! # Smooth coordinates for an axial annulus on a quadric -/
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

open Real RoundSphere TauCeti.HalfSpaceExtension

namespace Strip


variable {μ K : ℝ} {X : Ambient (n+1)}

def horizontal (X : Ambient (n+1)) := X - axial X • (pole n).val

def level (μ K r : ℝ) (X : Ambient (n+1)) :=
  √(K - μ*r^2) • angle (horizontal X) + r • (pole n).val

theorem axial_smooth (n : ℕ) : ContDiff ℝ ∞ (axial (n:=n)) :=
  (innerSL ℝ (pole n).val).contDiff

theorem horizontal_smooth (n : ℕ) : ContDiff ℝ ∞ (horizontal (n:=n)) :=
  contDiff_id.sub ((axial_smooth n).smul contDiff_const)

theorem horizontal_sq (h : quad μ X X = K) : ‖horizontal X‖ ^ 2 = K - μ * axial X ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,horizontal,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq (pole n).val,unit_norm,real_inner_comm (pole n).val X]
  simp only [quad,axial] at *
  linear_combination h

theorem horizontal_ne (h : quad μ X X = K) (hp : 0 < K - μ * axial X ^ 2) :
    horizontal X ≠ 0 := by
  rw [← horizontal_sq h] at hp
  exact fun he => by simp [he] at hp

theorem level_eq (h : quad μ X X = K) (hp : 0 < K - μ * axial X ^ 2) :
    level μ K (axial X) X = X := by
  rw [level,← horizontal_sq h,Real.sqrt_sq (norm_nonneg _),angle,
    smul_inv_smul₀ (norm_ne_zero_iff.mpr (horizontal_ne h hp)),horizontal,sub_add_cancel]

theorem level_mem (hX : horizontal X ≠ 0) {r : ℝ} (hp : 0 < K - μ * r ^ 2) :
    quad μ (level μ K r X) (level μ K r X) = K ∧ axial (level μ K r X) = r := by
  let z : Directions (n+1) := ⟨_,angle_unit hX⟩
  have he : ⟪(pole n).val,z.val⟫ = 0 := by
    change ⟪(pole n).val,‖horizontal X‖⁻¹ • (X - axial X • (pole n).val)⟫ = 0
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,unit_norm,one_pow,mul_one,← axial,sub_self,mul_zero]
  have hr : axial (level μ K r X) = r := by
    rw [axial,level,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      he,real_inner_self_eq_norm_sq,unit_norm]
    ring
  refine ⟨?_,hr⟩
  rw [quad,hr]
  let c := √(K - μ*r^2)
  change ⟪c • z.val + r • (pole n).val,c • z.val + r • (pole n).val⟫ + _ = _
  have hc : c^2 = K - μ*r^2 := Real.sq_sqrt hp.le
  simp only [inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,unit_norm,Real.norm_eq_abs,mul_one,sq_abs,he,real_inner_comm (pole n).val z.val]
  linear_combination hc

theorem level_smooth (hX : horizontal X ≠ 0) {r : ℝ} (hp : 0 < K - μ * r ^ 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Ambient (n+1) => level μ K p.1 p.2) (r,X) := by
  have ha := (angle_smooth hX).comp X (horizontal_smooth n).contDiffAt
  have hs : ContDiff ℝ ∞ (fun p : ℝ × Ambient (n+1) => K - μ * p.1 ^ 2) := by fun_prop
  exact ((hs.contDiffAt.sqrt hp.ne').smul
    (ha.comp (g:=angle ∘ horizontal) (f:=Prod.snd) (r,X) contDiffAt_snd)).add
      (contDiffAt_fst.smul contDiffAt_const)

variable {K₀ : Set (Ambient (n+1) × Ambient (n+1))} {f : SphericalDatum n}

theorem representative {V : Set (Ambient (n+1))} {π₀ : Ambient (n+1) → Ambient (n+1)}
    (hab : a < b) (hp : ∀ r ∈ Icc a b, 0 < K - μ * r ^ 2)
    (ho : IsOpen V) (hs : ∀ v ∈ V, ContDiffAt ℝ ∞ π₀ v)
    (hm : ∀ z ∈ K₀, quad μ z.1 z.1 = K ∧ axial z.1 ∈ Icc a b ∧ z.2 ∈ V ∧ π₀ z.2 = z.2)
    (hi : ∀ X : Ambient (n+1), quad μ X X = K → axial X ∈ Icc a b →
      ∀ v ∈ V, (X,π₀ v) ∈ K₀)
    (hf : ∀ z ∈ Ioi (0:ℝ) ×ˢ K₀, ContDiffAt ℝ ∞ f z) : SmoothRepresentative K₀ f := by
  let U := Ioi (0:ℝ) ×ˢ (({X : Ambient (n+1) | horizontal X ≠ 0}) ×ˢ V)
  have hu : IsOpen U := isOpen_Ioi.prod
    ((isOpen_ne_fun (horizontal_smooth n).continuous continuous_const).prod ho)
  let α (z : ℝ × Args (Ambient (n+1))) : Args (Ambient (n+1)) :=
    (z.2.1,level μ K z.1 z.2.2.1,π₀ z.2.2.2)
  have hα (z : ℝ × Args (Ambient (n+1))) (hz : z.1 ∈ Icc a b) (hu' : z.2 ∈ U) :
      ContDiffAt ℝ ∞ (f ∘ α) z := by
    obtain ⟨hl,hr⟩ := level_mem hu'.2.1 (hp _ hz)
    have hmem : α z ∈ Ioi (0:ℝ) ×ˢ K₀ :=
      ⟨hu'.1,hi _ hl (hr.symm ▸ hz) _ hu'.2.2⟩
    refine (hf _ hmem).comp _ (contDiffAt_snd.fst.prodMk (ContDiffAt.prodMk ?_ ?_))
    · exact (level_smooth hu'.2.1 (hp _ hz)).comp
        (f:=fun z : ℝ × Args (Ambient (n+1)) => (z.1,z.2.2.1)) z
        (contDiffAt_fst.prodMk contDiffAt_snd.snd.fst)
    exact (hs _ hu'.2.2).comp (g:=π₀) (f:=fun z : ℝ × Args (Ambient (n+1)) => z.2.2.2)
      z contDiffAt_snd.snd.snd
  obtain ⟨g,he,hg⟩ := extension hab hu hα
  let L := fun z : Args (Ambient (n+1)) => (axial z.2.1,z)
  have hL : ContDiff ℝ ∞ L :=
    ((axial_smooth n).comp (contDiff_snd.fst)).prodMk contDiff_id
  refine ⟨g ∘ L,U,hu,?_,fun z hz => ((hg (L z) hz).comp z hL.contDiffAt).contDiffWithinAt,?_⟩
  · intro p h
    obtain ⟨hq,hr,hv,_⟩ := hm _ h.2
    exact ⟨h.1,horizontal_ne hq (hp _ hr),hv⟩
  intro p h
  obtain ⟨hq,hr,_,hv⟩ := hm _ h.2
  rw [Function.comp_apply,he (show L p ∈ Icc a b ×ˢ univ from ⟨hr,mem_univ _⟩)]
  simp only [Function.comp_apply,α,L,hv,level_eq hq (hp _ hr),Prod.mk.eta]

end Strip

end ParabolicCurvature.Analysis.Polar
