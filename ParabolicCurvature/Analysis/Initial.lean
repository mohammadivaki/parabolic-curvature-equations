module

public import ParabolicCurvature.Analysis.Cylinder

/-! # Estimates on translated time intervals -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical ChristoffelMinkowski.Short
open TauCeti.PDE
open scoped Matrix.Norms.Elementwise

namespace ParabolicCurvature.Analysis

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ} {hT : 0 < T}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

attribute [local instance] derivativesGroup derivativesSpace bilinearGroup bilinearSpace
  dualGroup dualSpace derivativesFinite

open LabelFlow Continuation

variable {G : Point n → ℝ} {Ω : Set (Point n)} {s : Ambient n → ℝ}
    {u v : ℝ → Ambient n → ℝ} {I J : Set ℝ} {R : ℝ}

open Radial.SmoothSymbol (sym sym_hessian sym_apply raw_apply)

namespace EK

variable {q : Jet n} {x : Ambient n} {f : Ambient n → ℝ} {K : Set (Point n)}
    {A B : Mat n} {r a b : ℝ} {J : Set (Jet n)}

variable {U P : Set (Ambient n)}

def window (u : ℝ → Ambient n → ℝ) (a : ℝ) (y : Ambient n) (t : ℝ) :=
  u (t+a) y

theorem window_solves (F : Flow G Ω (Icc 0 T) u) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hK : ∀ t ∈ Icc 0 T, ∀ x : Directions n, data (u t) x.val ∈ K)
    (hp : P ⊆ offZero n) (hr : r ∈ Ioc (0:ℝ) 1) (ha : 0 ≤ a) (ha' : r + a < T) :
    Cylinder G (jets P K) (interior P) r (window u a) := by
  have ht (t : ℝ) (h : t ∈ Ioc (0:ℝ) r) : t+a ∈ Ioo 0 T :=
    ⟨add_pos_of_pos_of_nonneg h.1 ha,(add_le_add_left h.2 _).trans_lt ha'⟩
  have hT : 0 < T := (add_pos_of_pos_of_nonneg hr.1 ha).trans ha'
  constructor
  · rintro ⟨y,t⟩ ⟨hy,h⟩
    have hh := ht t h
    have hu : ContDiffAt ℝ ∞ u.uncurry (t+a,y) := by
      apply contDiffAt_infty.mpr
      intro m
      have hJ : ContDiffOn ℝ m u.uncurry (Icc 0 T ×ˢ offZero n) := by
        simpa using (F.mixed hT ho hg m).joint
      exact hJ.contDiffAt (prod_mem_nhds (Icc_mem_nhds hh.1 hh.2)
        ((offZero_open n).mem_nhds (hp (interior_subset hy))))
    exact hu.comp (f:=fun z : Ambient n × ℝ => (z.2+a,z.1)) (y,t)
      ((contDiffAt_snd.add contDiffAt_const).prodMk contDiffAt_fst)
  · intro y hy t h
    have hh := Ioo_subset_Icc_self (ht t h)
    exact jet_mem (rays F hh) (hp (interior_subset hy)) (interior_subset hy)
      ⟨h.1.le,h.2.trans hr.2⟩ (hK _ hh _)
  intro y hy t h
  have hh := ht t h
  have hh' := Ioo_subset_Icc_self hh
  have hd := (F.eqn _ hh' (directionOf y)).2.congr
    (fun s hs => F.radial s hs y) (F.radial _ hh' y)
  have he := (hd.hasDerivAt (Icc_mem_nhds hh.1 hh.2)).comp t ((hasDerivAt_id' t).add_const a)
  rw [mul_one] at he
  exact he.deriv.trans (ray_eval (rays F hh') (hp (interior_subset hy)) G t).symm

theorem earlier (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω) (he : Parabolic G Ω)
    (F₀ : Flow G Ω (Icc 0 R) v) (hu : IsCompact U) (huo : U ⊆ offZero n) (m : ℕ) :
    ∃ C : ℝ, ∀ T u, Flow G Ω (Icc 0 T) u → u 0 = v 0 →
      ∀ t ∈ Icc 0 T, t ≤ R → ∀ x ∈ U, ‖iteratedFDeriv ℝ m (u t) x‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hu).exists_bound_of_continuousOn
    ((F₀.joint m).mono (prod_mono Subset.rfl huo))
  refine ⟨C,?_⟩
  intro T u F h₀ t ht htr x hx
  have h : u t = v t := (F.restrict (Icc_subset_Icc_right ht.2) (fun _ _ => rfl)).unique
    (F₀.restrict (Icc_subset_Icc_right htr) (fun _ _ => rfl)) ho hg he h₀ ⟨ht.1,le_rfl⟩
  rw [h]
  exact hC (t,x) ⟨⟨ht.1,htr⟩,hx⟩

theorem up_to_end (F : Flow G Ω (Icc 0 T) u) (hT : 0 < T)
    (hx : x ∈ offZero n) (m : ℕ) {C : ℝ}
    (h : ∀ t ∈ Ico 0 T, ‖iteratedFDeriv ℝ m (u t) x‖ ≤ C) :
    ∀ t ∈ Icc 0 T, ‖iteratedFDeriv ℝ m (u t) x‖ ≤ C := by
  have hc : ContinuousOn (fun t => ‖iteratedFDeriv ℝ m (u t) x‖) (Icc 0 T) :=
    ((F.joint m).comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,hx⟩)).norm
  have hh := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=C))
  have hs : Ico 0 T ⊆ Icc 0 T ∩ (fun t => ‖iteratedFDeriv ℝ m (u t) x‖) ⁻¹' Iic C :=
    fun t ht => ⟨Ico_subset_Icc_self ht,h t ht⟩
  have h' := closure_minimal hs hh
  rw [closure_Ico hT.ne] at h'
  exact fun _ ht => (h' ht).2

end EK

end ParabolicCurvature.Analysis
