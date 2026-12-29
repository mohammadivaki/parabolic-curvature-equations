import ParabolicCurvature.DeSitterTest
import ParabolicCurvature.EvolutionCurvedDeSitterGeometry

/-! # A uniform strict inequality in the hyperbolic Gauss image -/
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical

namespace ParabolicCurvature.Evolution

open RoundSphere (pole equator)
open Real HyperbolicMotion

variable {n : ℕ} {a b c q R : ℝ} {F : (Fin n → ℝ) → ℝ}
    {ψ : Ambient (n+1) → ℝ} {x v : Ambient (n+1)}

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 1024

namespace HyperbolicTest

def extension (c : ℝ) (ψ : Ambient (n+1) → ℝ) (x : Ambient (n+1)) :=
  c * ψ (project (-1) x)

def power (c q : ℝ) (ψ : Ambient (n+1) → ℝ) (x : Ambient (n+1)) :=
  extension c ψ x ^ (1/q)

def unitPairs (n : ℕ) (b : ℝ) : Set (Ambient (n+1) × Ambient (n+1)) :=
  {p | p.1 ∈ annulus n 0 b ∧ quad (-1) p.2 p.2 = 1 ∧ |axial p.2| ≤ cosh b ∧
    quad (-1) p.2 p.1 = 0}

theorem pairs_compact (n : ℕ) (b : ℝ) : IsCompact (unitPairs n b) := by
  let V := Ambient (n+1)
  have hc : Continuous (fun p : V × V => quad (-1) p.2 p.1) := by
    unfold quad axial; fun_prop
  have hd : Continuous (fun p : V × V => quad (-1) p.2 p.2) := by
    unfold quad axial; fun_prop
  have he : Continuous (fun p : V × V => |axial p.2|) := by unfold axial; fun_prop
  have hi := (compact n 0 b).prod (isCompact_closedBall (0 : Ambient (n+1)) (1+2*cosh b))
  apply hi.of_isClosed_subset
  · exact ((compact n 0 b).isClosed.preimage continuous_fst).inter
      ((isClosed_eq hd continuous_const).inter ((isClosed_le he continuous_const).inter
        (isClosed_eq hc continuous_const)))
  rintro p ⟨hp,hq,ha,_⟩
  refine ⟨hp,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  have hh : axial p.2 ^ 2 ≤ cosh b ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha _
  rw [quad,real_inner_self_eq_norm_sq] at hq
  nlinarith only [hh,hq,cosh_pos b]

theorem in_future (hx : x ∈ annulus n 0 b) : x ∈ futureUnit n :=
  ⟨hx.1,(cosh_pos _).trans_le hx.2.1⟩

theorem project_normal (hx : x ∈ futureUnit n) : project (-1) x = x :=
  project_eq (by rw [hx.1];norm_num)

variable (h : HyperbolicTest ψ q) (hc : 0 < c)
include h hc

theorem pow_pos (hx : x ∈ futureUnit n) : 0 < power c q ψ x := by
  rw [power,extension,project_normal hx]
  exact rpow_pos_of_pos (mul_pos hc (h.positive _ hx)) _

theorem pow_smooth (hx : x ∈ futureUnit n) : ContDiffAt ℝ ∞ (power c q ψ) x := by
  have hd := h.smooth _ hx
  have hp := h.positive _ hx
  have he := project_smooth (k:=-1) (x:=x) (by rw [hx.1];norm_num)
  have hf : ContDiffAt ℝ ∞ ψ (project (-1) x) := by rw [project_normal hx]; exact hd
  refine (contDiffAt_const.mul (hf.comp x he)).rpow_const_of_ne ?_
  simp only [Function.comp_apply,project_normal hx]
  exact (mul_pos hc hp).ne'

theorem power_hessian (hx : x ∈ futureUnit n) (hv : quad (-1) v v = 1)
    (ho : quad (-1) v x = 0) :
    fderiv ℝ (fderiv ℝ (power c q ψ)) x v v < power c q ψ x := by
  let g := power c q ψ
  have hd := h.pow_smooth hc hx
  have hz : fderiv ℝ g x x = 0 := by
    have hu := (hasDerivAt_id' (1:ℝ)).smul_const x
    rw [one_smul] at hu
    have ht := (diff hd).hasFDerivAt.comp_hasDerivAt_of_eq 1 hu (one_smul _ _).symm
    apply ht.unique ((hasDerivAt_const _ (g x)).congr_of_eventuallyEq _)
    filter_upwards [eventually_gt_nhds one_pos] with t ht'
    have hh : -1 * quad (-1) x x = 1 := by rw [hx.1];norm_num
    simp only [Function.comp_apply,g,power,extension,project_smul hh ht',project_eq hh]
  have hax : Continuous (fun t => axial (geodesic x v t)) := by
    unfold axial geodesic; fun_prop
  have he : (fun t => power c q ψ (geodesic x v t)) =ᶠ[𝓝 0]
      (fun t => c ^ (1/q) * ψ (geodesic x v t) ^ (1/q)) := by
    have h₀ : 0 < axial (geodesic x v 0) := by simpa [geodesic] using hx.2
    filter_upwards [(hax.tendsto 0).eventually (lt_mem_nhds h₀)] with t ht
    have ht' : geodesic x v t ∈ futureUnit n := ⟨geodesic_unit hx.1 hv ho _,ht⟩
    rw [power,extension,project_normal ht',mul_rpow hc.le (h.positive _ ht').le]
  have hd' := he.deriv.deriv_eq
  rw [geodesic_hessian hd hz,deriv_const_mul_field',deriv_const_mul_field] at hd'
  rw [hd']
  refine (mul_lt_mul_of_pos_left (h.hessian _ hx _ hv ho) (rpow_pos_of_pos hc _)).trans_eq ?_
  rw [power,extension,project_normal hx,mul_rpow hc.le (h.positive _ hx).le]

def testValue (c q : ℝ) (ψ : Ambient (n+1) → ℝ) (p : Ambient (n+1) × Ambient (n+1)) :=
  1 - fderiv ℝ (fderiv ℝ (power c q ψ)) p.1 p.2 p.2 / power c q ψ p.1

theorem uniform (b : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ unitPairs n b, ε ≤ testValue c q ψ p := by
  have hd : ContinuousOn (testValue c q ψ) (unitPairs n b) := by
    intro p hp
    have hu := in_future hp.1
    have hh := h.pow_smooth hc hu
    have hD := ((hh.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuousAt
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.sub
      ((((hD.comp (f:=Prod.fst) continuousAt_fst).clm_apply continuousAt_snd).clm_apply
        continuousAt_snd).div (hh.continuousAt.comp (f:=Prod.fst) continuousAt_fst)
          (h.pow_pos hc hu).ne')
  rcases (unitPairs n b).eq_empty_or_nonempty with h₀|h₀
  · exact ⟨1,one_pos,by simp [h₀]⟩
  obtain ⟨p,hp,hm⟩ := (pairs_compact n b).exists_isMinOn h₀ hd
  have hu := in_future hp.1
  refine ⟨_,sub_pos.mpr ((div_lt_one (h.pow_pos hc hu)).mpr
    (h.power_hessian hc hu hp.2.1 hp.2.2.2)),fun _ hx => hm hx⟩

end HyperbolicTest

namespace Slab

open HyperbolicTest

variable {M U : Type} [TopologicalSpace M] [NormedAddCommGroup U]
    [NormedSpace ℝ U] {S : Slab M U (Ambient (n+1)) F}

theorem DeSitter.test [CompactSpace M] (h : S.DeSitter a b) (ha : 0 < a)
    (h₀ : ∀ x ∈ S.initial, S.support x ≤ cosh b) (hc : 0 < c) (hψ : HyperbolicTest ψ q)
    {ε : ℝ} (he : ∀ p ∈ unitPairs n b, ε ≤ testValue c q ψ p) (x : M) (i : Fin n) :
    Power.ratio (S.chart x) q (extension c ψ) i ≤ 1 - ε := by
  let z := (S.chart x).N (S.chart x).z
  let v := (S.chart x).E i
  have hz : z ∈ annulus n 0 b := by
    refine ⟨h.normal_unit x,?_⟩
    rw [← h.support_eq x,cosh_zero]
    exact ⟨h.support_ge x,h.support_le ha h₀ x⟩
  have hv : |axial v| ≤ cosh b := by
    rw [h.rho_eq]
    exact (h.rho_le x i).trans (h.support_le ha h₀ x)
  have ho : quad (-1) v z = 0 := by
    rw [← h.metric x]
    exact (S.frame x).perpE i
  have hh := he (z,v) ⟨hz,h.tangent_unit x i,hv,ho⟩
  rw [testValue] at hh
  have hd := second_line_zero v (hψ.pow_smooth hc (in_future hz))
  change deriv (deriv (fun y => power c q ψ (z + y • v))) 0 / power c q ψ z ≤ 1 - ε
  rw [hd]
  exact le_sub_comm.mp hh

end Slab
end ParabolicCurvature.Evolution
