import ParabolicCurvature.QuadCylinder

/-! # Smooth representatives for the prescribed data of Theorem 3.2 -/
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


open HyperbolicMotion (project project_eq)
variable {v : Ambient (n+1)} {k : ℝ} {f : SphericalDatum n}

theorem quad_smooth (n : ℕ) (μ : ℝ) :
    ContDiff ℝ ∞ (fun w : Ambient (n+1) => quad μ w w) :=
  (contDiff_id.inner ℝ contDiff_id).add
    ((contDiff_const.mul (axial_smooth n)).mul (axial_smooth n))

theorem smooth_project (h : 0 < k * quad (-1) v v) : ContDiffAt ℝ ∞ (project k) v := by
  have hh : ContDiff ℝ ∞ (fun w : Ambient (n+1) => k * quad (-1) w w) :=
    contDiff_const.mul (quad_smooth n (-1))
  have hs : ContDiffAt ℝ ∞ (fun w : Ambient (n+1) => √(k * quad (-1) w w)) v :=
    hh.contDiffAt.sqrt h.ne'
  exact (hs.inv (Real.sqrt_pos.mpr h).ne').smul contDiffAt_id

theorem quad_project (h : 0 < k * quad (-1) v v) :
    k * quad (-1) (project k v) (project k v) = 1 := by
  let c := (√(k * quad (-1) v v))⁻¹
  have he : quad (-1) (c • v) (c • v) = c ^ 2 * quad (-1) v v := by
    simp only [quad,axial,real_inner_smul_left,real_inner_smul_right]
    ring
  change k * quad (-1) (c • v) (c • v) = 1
  rw [he,mul_left_comm,show c^2 = (k * quad (-1) v v)⁻¹ by
    rw [show c = _ from rfl,inv_pow,Real.sq_sqrt h.le],inv_mul_cancel₀ h.ne']

theorem quad_unit (X : Ambient (n+1)) : quad 1 X X = 1 ↔ ‖X‖ = 1 := by
  simp only [quad,real_inner_self_eq_norm_sq,sub_self,zero_mul,add_zero]
  rw [← sq_eq_sq₀ (norm_nonneg X) zero_le_one,one_pow]

theorem sphere_representative (h : SphericalData F f a b) :
    SmoothRepresentative (spherePairs n a b) f := by
  have hb : 0 < b := h.inner.trans h.order
  have hab : cos b < cos a := cos_lt_cos_of_nonneg_of_le_pi_div_two h.inner.le
    h.outer.le h.order
  have ha : cos a < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl
      (h.order.trans h.outer).le h.inner
  have ht (r : ℝ) (hr : r ∈ Icc (cos b) (cos a)) : 0 < 1 - 1 * r ^ 2 := by
    have hr' := (cos_pos_of_mem_Ioo (x:=b) ⟨by linarith [Real.pi_pos],h.outer⟩).trans_le hr.1
    nlinarith [hr.2.trans_lt ha]
  refine representative (V:={v : Ambient (n+1) | v ≠ 0}) (π₀:=angle) hab ht
    (isOpen_ne_fun continuous_id continuous_const) (fun _ hv => angle_smooth hv)
    ?_ ?_ ?_
  · intro p hp
    have hn : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp.2
    exact ⟨(quad_unit _).mpr hp.1.1,hp.1.2,norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero),
      by simp [angle,hn]⟩
  · intro X hX hr v hv
    exact ⟨⟨(quad_unit _).mp hX,hr⟩,angle_unit hv⟩
  exact fun z hz => h.smooth _ hz.1 _ hz.2.1 ⟨_,hz.2.2⟩

theorem hyperbolic_representative (h : HyperbolicData F f a b) :
    SmoothRepresentative (hyperbolicPairs n a b) f := by
  have hab : cosh a < cosh b := cosh_lt_cosh.mpr (by
    rw [abs_of_pos h.inner,abs_of_pos (h.inner.trans h.order)]; exact h.order)
  have ht (r : ℝ) (hr : r ∈ Icc (cosh a) (cosh b)) : 0 < -1 - -1 * r ^ 2 := by
    nlinarith [(one_lt_cosh.mpr h.inner.ne').trans_le hr.1]
  refine representative (V:={v : Ambient (n+1) | 0 < 1 * quad (-1) v v})
    (π₀:=project 1) hab ht
    (isOpen_lt continuous_const (continuous_const.mul (quad_smooth n (-1)).continuous))
    (fun _ hv => smooth_project hv) ?_ ?_ ?_
  · intro p hp
    have he : 1 * quad (-1) p.2 p.2 = 1 := (one_mul _).trans hp.2
    exact ⟨hp.1.1,hp.1.2,one_pos.trans_eq he.symm,project_eq he⟩
  · intro X hX hr v hv
    exact ⟨⟨hX,hr⟩,(one_mul _).symm.trans (quad_project hv)⟩
  exact fun z hz => h.smooth _ hz.1 _ hz.2.1 _ hz.2.2

theorem deSitter_representative (h : DeSitterData F f a b) :
    SmoothRepresentative (deSitterPairs n a b) f := by
  have ht (r : ℝ) (_hr : r ∈ Icc (sinh a) (sinh b)) : 0 < 1 - -1 * r ^ 2 := by
    nlinarith [sq_nonneg r]
  have h₁ : IsOpen {v : Ambient (n+1) | 0 < -1 * quad (-1) v v} :=
    isOpen_lt continuous_const (continuous_const.mul (quad_smooth n (-1)).continuous)
  have h₂ : IsOpen {v : Ambient (n+1) | 0 < axial v} :=
    isOpen_lt continuous_const (axial_smooth n).continuous
  refine representative (V:={v : Ambient (n+1) | 0 < -1 * quad (-1) v v ∧ 0 < axial v})
    (π₀:=project (-1)) (sinh_lt_sinh.mpr h.order) ht
    (h₁.inter h₂)
    (fun _ hv => smooth_project hv.1) ?_ ?_ ?_
  · intro p hp
    have he : -1 * quad (-1) p.2 p.2 = 1 := by rw [hp.2.1]; norm_num
    exact ⟨hp.1.1,hp.1.2,⟨one_pos.trans_eq he.symm,hp.2.2⟩,project_eq he⟩
  · intro X hX hr v hv
    refine ⟨⟨hX,hr⟩,?_,?_⟩
    · have he := quad_project hv.1
      linarith
    rw [axial,project,real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hv.1)) hv.2
  exact fun z hz => h.smooth _ hz.1 _ hz.2.1 _ hz.2.2.1 hz.2.2.2

end Strip

end ParabolicCurvature.Analysis.Polar
