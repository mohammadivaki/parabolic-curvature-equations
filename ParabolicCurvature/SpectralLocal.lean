import ParabolicCurvature.SpectralSimple
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Reduction of the spectral extension to repeated principal curvatures -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ParabolicCurvature

variable {n : ℕ} {x y : Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000


/-- Local spectral calculus for the given speed at repeated positive
principal curvatures of product one. Only the values on the hypersurface
of product one enter this condition. -/
def HasCollisionLift (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ gammaPlus n, sigma n x = 1 → ¬ Function.Injective x →
    ∃ g : (Fin n → ℝ) → ℝ, (∀ᶠ z in 𝓝 (elementaryInvariants x), ContDiffAt ℝ ∞ g z) ∧
      ∀ᶠ y in 𝓝 x, sigma n y = 1 → g (elementaryInvariants y) = F y

namespace Elementary

/-- Near any fixed coefficient vector the positive spectra of product one
are bounded by their trace. The product condition keeps the spectra away
from the boundary of the positive cone. -/
theorem nearby_fibers (hn : 0 < n) (z : Fin n → ℝ) {W : Set (Fin n → ℝ)}
    (hw : IsOpen W)
    (h : ∀ y ∈ gammaPlus n, sigma n y = 1 → elementaryInvariants y = z → y ∈ W) :
    ∀ᶠ u in 𝓝 z, ∀ y ∈ gammaPlus n, sigma n y = 1 → elementaryInvariants y = u → y ∈ W := by
  let i : Fin n := ⟨0,hn⟩
  let B := z i + 1
  let K := Icc (0 : Fin n → ℝ) (fun _ ↦ B) ∩ {y | sigma n y = 1}
  have hk : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_eq (sigma_smooth n n).continuous continuous_const)
  have hc : IsClosed (elementaryInvariants '' (K ∩ Wᶜ)) :=
    ((hk.inter_right hw.isClosed_compl).image (analytic n).continuous).isClosed
  have hz : z ∉ elementaryInvariants '' (K ∩ Wᶜ) := by
    rintro ⟨y,⟨⟨hyk,hyu⟩,hyw⟩,hy⟩
    refine hyw (h y ?_ hyu hy)
    intro j
    refine lt_of_le_of_ne (hyk.1 j) fun hj ↦ ?_
    have hf : sigma n y = 0 := (ChristoffelMinkowski.pk_top y).trans
      (Finset.prod_eq_zero (Finset.mem_univ j) hj.symm)
    exact one_ne_zero ((show sigma n y = 1 from hyu).symm.trans hf)
  filter_upwards [hc.isOpen_compl.eventually_mem hz,
    (continuous_apply i).continuousAt.eventually (gt_mem_nhds (show z i < B from lt_add_one _))]
    with u hu hb
  intro y hyp hyu hy
  by_contra hw'
  refine hu ⟨y,⟨⟨⟨fun j ↦ (hyp j).le,?_⟩,hyu⟩,hw'⟩,hy⟩
  intro j
  calc
    y j ≤ ∑ j, y j := Finset.single_le_sum (f:=y) (fun j _ ↦ (hyp j).le) (Finset.mem_univ j)
    _ = elementaryInvariants y i := (ChristoffelMinkowski.pk_one y).symm
    _ = u i := congrFun hy _
    _ ≤ B := le_of_lt hb

def prescribed (F : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : Set ℝ :=
  {r | ∀ y ∈ gammaPlus n, sigma n y = 1 → elementaryInvariants y = z → r = F y}

theorem convex_prescribed (F : (Fin n → ℝ) → ℝ) (z : Fin n → ℝ) : Convex ℝ (prescribed F z) := by
  intro r hr s hs a b _ _ hab y hyp hyu hy
  rw [hr y hyp hyu hy,hs y hyp hyu hy,smul_eq_mul,smul_eq_mul,← add_mul,hab,one_mul]

theorem invariant (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    elementaryInvariants (x ∘ σ) = elementaryInvariants x :=
  funext fun _ ↦ sigma_symmetric _ _ _

theorem local_prescribed (h : HasCollisionLift F) (hF : Assumption31i F) (z : Fin n → ℝ) :
    ∃ g : (Fin n → ℝ) → ℝ, ∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ g u ∧ g u ∈ prescribed F u := by
  have hn : 0 < n := by exact_mod_cast hF.dimension_pos
  by_cases hx : ∃ x ∈ gammaPlus n, sigma n x = 1 ∧ elementaryInvariants x = z
  · obtain ⟨x,hxp,hxu,rfl⟩ := hx
    have hg : ∃ g : (Fin n → ℝ) → ℝ,
        (∀ᶠ z in 𝓝 (elementaryInvariants x), ContDiffAt ℝ ∞ g z) ∧
          ∀ᶠ y in 𝓝 x, sigma n y = 1 → g (elementaryInvariants y) = F y := by
      by_cases hj : Function.Injective x
      · obtain ⟨g,hs,he⟩ := local_of_simple hj hxp hF
        exact ⟨g,hs,he.mono fun _ hy _ ↦ hy⟩
      exact h x hxp hxu hj
    obtain ⟨g,hs,he⟩ := hg
    obtain ⟨V,hv,hvo,hxv⟩ := mem_nhds_iff.mp he
    let W := ⋃ σ : Equiv.Perm (Fin n), (fun y : Fin n → ℝ ↦ y ∘ σ) ⁻¹' V
    have hw : IsOpen W := isOpen_iUnion fun σ ↦
      hvo.preimage (continuous_pi fun j ↦ continuous_apply (σ j))
    have hxw : ∀ y ∈ gammaPlus n, sigma n y = 1 →
        elementaryInvariants y = elementaryInvariants x → y ∈ W := by
      intro y _ _ hy
      obtain ⟨σ,hσ⟩ := same_fiber hy.symm
      exact mem_iUnion.mpr ⟨σ,show y ∘ σ ∈ V from hσ ▸ hxv⟩
    refine ⟨g,?_⟩
    filter_upwards [hs,nearby_fibers hn _ hw hxw] with u hu hw'
    refine ⟨hu,?_⟩
    intro y hyp hyu hy
    obtain ⟨σ,hσ⟩ := mem_iUnion.mp (hw' y hyp hyu hy)
    have ht : g (elementaryInvariants (y ∘ σ)) = F (y ∘ σ) :=
      hv hσ ((sigma_symmetric n _ σ).trans hyu)
    rwa [invariant,hy,hF.symmetric _ hyp σ] at ht
  have he : ∀ y ∈ gammaPlus n, sigma n y = 1 →
      elementaryInvariants y = z → y ∈ (∅ : Set (Fin n → ℝ)) :=
    fun y hyp hyu hy ↦ (hx ⟨y,hyp,hyu,hy⟩).elim
  refine ⟨fun _ ↦ 0,?_⟩
  filter_upwards [nearby_fibers hn z isOpen_empty he] with u hu
  exact ⟨contDiffAt_const,fun y hyp hyu hy ↦ (hu y hyp hyu hy).elim⟩

/-- A partition of unity in the coefficients joins the local functions.
On each normalized positive spectrum all the local functions agree. -/
theorem global_prescribed (h : HasCollisionLift F) (hF : Assumption31i F) :
    ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ g ∧
      ∀ x ∈ gammaPlus n, sigma n x = 1 → g (elementaryInvariants x) = F x := by
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
      (modelWithCornersSelf ℝ (Fin n → ℝ)) (n:=⊤) (convex_prescribed F) (by
    intro z
    obtain ⟨g,hl⟩ := local_prescribed h hF z
    exact ⟨{u | ContDiffAt ℝ ∞ g u ∧ g u ∈ prescribed F u},hl,g,
      contMDiffOn_iff_contDiffOn.mpr (fun _ hu ↦ hu.1.contDiffWithinAt),fun _ hu ↦ hu.2⟩)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x hx hu ↦ hg _ x hx hu rfl⟩

end Elementary

namespace HasCollisionLift

open SchwarzFactorization Real

/-- It suffices to construct smooth local representatives of the prescribed
speed at the repeated spectra of product one. -/
theorem spectralLift (h : HasCollisionLift F) (hF : Assumption31i F) :
    HasSpectralLift F := by
  have hn : 0 < n := by exact_mod_cast hF.dimension_pos
  let i : Fin n := ⟨n-1,by omega⟩
  have hi : i.val+1 = n := by dsimp [i]; omega
  obtain ⟨g,hg,he⟩ := Elementary.global_prescribed h hF
  refine ⟨fun v ↦ scale i v * g (rescale i v),fun x hx ↦ ?_⟩
  have htop : elementaryInvariants x i = sigma n x := by
    rw [elementaryInvariants,hi]
    rfl
  have hv : 0 < elementaryInvariants x i := htop.symm ▸ sigma_pos le_rfl hx
  have hs := scale_pos hv
  refine ⟨(scale_smooth hv).mul (hg.contDiffAt.comp _ (rescale_smooth hv)),?_⟩
  have hu : sigma n ((scale i (elementaryInvariants x))⁻¹ • x) = 1 := by
    rw [sigma_homogeneous,inv_pow,scale,rpow_inv_natCast_pow hv.le hn.ne',htop,
      inv_mul_cancel₀ (sigma_pos le_rfl hx).ne']
  dsimp only
  rw [rescale_eq,he _ (gammaPlus_smul hx (inv_pos.mpr hs)) hu,
    hF.homogeneous _ hx _ (inv_pos.mpr hs),mul_inv_cancel_left₀ hs.ne']

theorem one (F : (Fin 1 → ℝ) → ℝ) : HasCollisionLift F :=
  fun _ _ _ h ↦ (h (fun _ _ _ ↦ Subsingleton.elim _ _)).elim

end HasCollisionLift

end ParabolicCurvature
