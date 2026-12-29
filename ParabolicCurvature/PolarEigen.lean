import ParabolicCurvature.EuclideanTheorems
import ParabolicCurvature.SpectralSimple

/-! # Ordered principal curvatures, including multiple eigenvalues -/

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

open Matrix Classical

def eigen (z : Point n) : Fin n → ℝ :=
  if h : z ∈ rootDomain n then
    let r := (root_principal h).choose
    r ∘ Tuple.sort r
  else fun _ => 1

theorem eigen_frame (h : z ∈ rootDomain n) :
    eigen z ∈ gammaPlus n ∧ Monotone (eigen z) ∧
    ∃ e, Newton.Frame (unitNormal z) e ∧ compression z e = diagonal (eigen z) := by
  let r := (root_principal h).choose
  have H : r ∈ gammaPlus n ∧ ∃ e, Newton.Frame (unitNormal z) e ∧ compression z e = diagonal r :=
    (root_principal h).choose_spec
  obtain ⟨hr,e,he,hd⟩ := H
  let σ := Tuple.sort r
  rw [eigen,dite_eq_left h]
  refine ⟨fun i => hr (σ i),Tuple.monotone_sort r,e ∘ σ,⟨he.unit,fun i => he.normal _,?_,?_⟩,?_⟩
  · intro i j
    simp only [Function.comp_apply,he.orth,σ.injective.eq_iff]
  · intro v
    exact (Equiv.sum_comp σ (fun i => ⟪e i,v⟫ • e i)).trans (he.expansion v)
  · ext i j
    change compression z e (σ i) (σ j) = diagonal (r ∘ σ) i j
    simp only [hd,diagonal_apply,σ.injective.eq_iff,Function.comp_apply]

def coefficients (z : Point n) : Fin n → ℝ := fun i => radiusPolynomial (i.val+1) z

theorem eigen_coeff (h : z ∈ rootDomain n) :
    elementaryInvariants (eigen z) = coefficients z := by
  obtain ⟨_,_,e,he,hd⟩ := eigen_frame h
  funext i
  exact (radiusPolynomial_eq he (r:=eigen z) (U:=1) (by simpa using hd) (i.val+1)).symm

theorem eigen_continuous : ContinuousOn (eigen (n:=n)) (rootDomain n) := by
  intro z hz
  have hc : ContinuousAt coefficients z :=
    (contDiffAt_pi.mpr fun i => radiusPolynomial_smooth (i.val+1) hz :
      ContDiffAt ℝ ∞ coefficients z).continuousAt
  have hh : Tendsto (fun u => elementaryInvariants (eigen u)) (𝓝[rootDomain n] z)
      (𝓝 (coefficients z)) := by
    refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using (eigen_coeff hy).symm
  let B := ‖coefficients z‖ + 1
  apply (isCompact_closedBall (0 : Fin n → ℝ) (1 + (n+1:ℝ)*B)).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [hh.norm.eventually (gt_mem_nhds (show ‖coefficients z‖ < B from lt_add_one _))]
      with y hy
    rw [mem_closedBall,dist_zero_right]
    exact Invariants.real_roots_bound (by unfold B; positivity) (le_of_lt hy)
  intro x _ hx
  let l := comap eigen (𝓝 x) ⊓ (𝓝[rootDomain n] z)
  have : l.NeBot := neBot_inf_comap_iff_map'.mpr hx
  have he : Tendsto eigen l (𝓝 x) := tendsto_comap.mono_left inf_le_left
  have hl : l ≤ 𝓝[rootDomain n] z := inf_le_right
  have hx' : Monotone x := isClosed_monotone.mem_of_tendsto he
    (by filter_upwards [hl self_mem_nhdsWithin] with y hy using (eigen_frame hy).2.1)
  have hi : elementaryInvariants x = elementaryInvariants (eigen z) := by
    rw [eigen_coeff hz]
    exact tendsto_nhds_unique ((Elementary.analytic n).continuous.continuousAt.tendsto.comp he)
      (hh.mono_left hl)
  obtain ⟨σ,rfl⟩ := Elementary.same_fiber hi
  exact Tuple.unique_monotone (σ:=σ) (τ:=Equiv.refl _) hx' (eigen_frame hz).2.1

end ParabolicCurvature.Analysis.Polar
