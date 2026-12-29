import ParabolicCurvature.DualOperator

/-! # Parabolicity and concavity of the dual flow -/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open ChristoffelMinkowski.Short (Endomorphism)
open InnerProductSpace

namespace ParabolicCurvature.Analysis.Polar
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 250000

variable {n : ℕ} {F : (Fin n → ℝ) → ℝ} {z : Point n}

variable {m : CurvedLaw} {w d χ : ℝ → ℝ} {J : Set ℝ} {f : Point n → ℝ}
open Short (projection)

theorem oblique_nonzero {x y k : Ambient n} (hp : 0 < ⟪x,y⟫)
    (hk : k ≠ 0) (ht : ⟪y,k⟫ = 0) : projection x k ≠ 0 := by
  intro h
  rw [Short.projection_apply,Newton.project,sub_eq_zero] at h
  have hh : ⟪x,k⟫ = 0 := by
    have e := congrArg (fun a => ⟪y,a⟫) h
    rw [ht,real_inner_smul_right,real_inner_comm x y] at e
    exact (mul_eq_zero.mp e.symm).resolve_right hp.ne'
  exact hk (by rw [h,hh,zero_smul])

theorem dual_parabolic (hF : Assumption31i F) (W : Warping w d J)
    (hχ : ∀ r ∈ J, χ (ratio w d r) = r ∧ ContDiffAt ℝ ∞ χ (ratio w d r))
    (H : RadialSource m w J f) : Parabolic (dualSpeed F m w χ f) (dualDomain m w d χ J n) := by
  intro z hz k hk
  let Z := pull m w χ z
  let s := z.1.2.1
  let h := ‖Y z‖⁻¹
  let b := w Z.1.2.1
  let v := tilt m w Z
  let l := unfactor m.σ b v Z.2 (projection Z.1.1 k.val)
  let c := s*h*v/b^2
  have hr : Z ∈ base m w J n := hz.1.2.2.2.2
  have hw : 0 < b := (W.pos _ hr.2.1).1
  have hv : 0 < v := tilt_pos W hr
  have hc : 0 < c := div_pos (mul_pos (mul_pos hz.1.2.1
    (inv_pos.mpr (norm_pos_iff.mpr hz.1.2.2.1))) hv) (sq_pos_of_pos hw)
  have he := tilt_sq W hr
  rw [show tangential Z = Z.2 from pull_tangential hz.1] at he
  have hn : l ≠ 0 := by
    have ht := oblique_nonzero (pull_inner_pos hz.1)
      (norm_ne_zero_iff.mp (by rw [unit_norm k]; exact one_ne_zero)) hk
    exact fun e => ht (unfactor_injective hw hv he (e.trans (map_zero _).symm))
  have hl : ⟪(dualShape m w χ z).1.1,l⟫ = 0 := by
    let x : Directions n := ⟨Z.1.1,mem_sphere_zero_iff_norm.mpr (pull_unit hz.1)⟩
    have hp : Z.2 ∈ Tangent x :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (pull_tangent hz.1)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (unfactor_tangent m.σ b v hp (projection_mem x k.val))
  obtain ⟨hs,hp⟩ := inverse_regular hF hz.2
  have hk' : ⟪unitNormal z,k.val⟫ = 0 := by rw [unitNormal,real_inner_smul_left,hk,mul_zero]
  have eg : (fun t : ℝ => dualSpeed F m w χ f (z + t • increment k.val k.val)) =
      (fun t : ℝ => multiplier m w χ z *
        (evalShape (inverseCurvature F) (dualShape m w χ z + (c*t) • increment l l) -
          (f Z)⁻¹)) := by
    funext t
    have ea (A : Endomorphism n) :
        dualSpeed F m w χ f ((z.1.1,z.1.2.1,A),z.2) =
          multiplier m w χ z * (evalShape (inverseCurvature F)
            (responseJet m.σ b v s h Z.1.1 (unitNormal z) Z.2 A) - (f Z)⁻¹) := rfl
    have et : z + t • increment k.val k.val =
        ((z.1.1,z.1.2.1,z.1.2.2 + t • (innerSL ℝ k.val).smulRight k.val),z.2) := by
      rcases z with ⟨⟨x,r,A⟩,p⟩
      simp [increment,Prod.mk_add_mk]
    rw [et,ea,inverse_line m.σ b v s h _ _ _ _ _ hk']
    rfl
  have ha := derivative_increment (hs.differentiableAt (by simp)) (increment l l)
  have hd := ha.comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_mul c) (by simp)
  rw [mul_one] at hd
  have hg := derivative_increment ((dual_smooth hF W hχ H hz).differentiableAt (by simp))
    (increment k.val k.val)
  rw [eg] at hg
  have hd' := (hd.sub_const (f Z)⁻¹).const_mul (multiplier m w χ z)
  exact (hg.unique hd').symm ▸ mul_pos (multiplier_pos W hz.1) (mul_pos (hp _ hn hl) hc)


end ParabolicCurvature.Analysis.Polar
