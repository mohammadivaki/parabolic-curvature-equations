module

public import ParabolicCurvature.Analysis.Recovery
public import ParabolicCurvature.Analysis.Parabolicity

/-! # Compactness of the spatial jets of a degree zero extension -/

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

variable {P : Set (Ambient n)}

def recoverMatrix (q : Point n) : Mat n :=
  Matrix.of fun i j => recover q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem recoverMatrix_cont (n : ℕ) : Continuous (recoverMatrix (n:=n)) := by
  apply continuous_matrix
  intro i j
  simp only [recoverMatrix,Matrix.of_apply,recover]
  fun_prop

def encode (a : Ambient n × ℝ × Point n) : Jet n :=
  (a.1,a.2.1,a.2.2.1.2.1,‖a.1‖⁻¹ • a.2.2.2,‖a.1‖⁻¹^2 • recoverMatrix a.2.2)

theorem encoded (h : Radial.OnRays f) (hx : x ≠ 0) (t : ℝ) :
    encode (x,t,data f (directionOf x).val) = jetAt t f x := by
  have hh : ‖x‖⁻¹^2 • recoverMatrix (data f (directionOf x).val) = hessianMatrix f x := by
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,hessianMatrix_apply,ray_hess h hx,hessian_of_data h]
    rfl
  change (x,t,f (directionOf x).val,‖x‖⁻¹ • slope f (directionOf x).val,
    ‖x‖⁻¹^2 • recoverMatrix (data f (directionOf x).val)) = _
  rw [← ray_val h hx,← ray_grad h hx,hh]
  rfl

def jets (P : Set (Ambient n)) (K : Set (Point n)) : Set (Jet n) :=
  encode '' (P ×ˢ Icc (0:ℝ) 1 ×ˢ K) ∩ model ⁻¹' K

theorem jets_inside (hp : P ⊆ offZero n) (hk : K ⊆ Ω) : jets P K ⊆ domain Ω := by
  rintro _ ⟨⟨a,ha,rfl⟩,h⟩
  exact ⟨hp ha.1,hk h⟩

theorem jets_compact (hc : IsCompact P) (hp : P ⊆ offZero n) (hk : IsCompact K) :
    IsCompact (jets P K) := by
  let S := P ×ˢ Icc (0:ℝ) 1 ×ˢ K
  have he : ContinuousOn encode S := by
    have hr : ContinuousOn (fun a : Ambient n × ℝ × Point n => ‖a.1‖⁻¹) S :=
      continuous_fst.norm.continuousOn.inv₀ (fun _ h => norm_ne_zero_iff.mpr (hp h.1))
    exact continuousOn_fst.prodMk (continuousOn_snd.fst.prodMk
      (continuousOn_snd.snd.fst.snd.fst.prodMk ((hr.smul continuousOn_snd.snd.snd).prodMk
        ((hr.pow 2).smul ((recoverMatrix_cont n).comp continuous_snd.snd).continuousOn))))
  have hm : ContinuousOn model (encode '' S) := by
    rintro _ ⟨a,ha,rfl⟩
    exact (model_smooth (q:=encode a) (hp ha.1)).continuousAt.continuousWithinAt
  have h := (hc.prod (isCompact_Icc.prod hk)).image_of_continuousOn he
  exact h.of_isClosed_subset (hm.preimage_isClosed_of_isClosed h.isClosed hk.isClosed) inter_subset_left

theorem jet_mem (h : Radial.OnRays f) (hx : x ≠ 0) (hxP : x ∈ P)
    (ht : T ∈ Icc (0:ℝ) 1) (hK : data f (directionOf x).val ∈ K) :
    jetAt T f x ∈ jets P K :=
  ⟨⟨(x,T,data f (directionOf x).val),⟨hxP,ht,hK⟩,encoded h hx T⟩,
    show model (jetAt T f x) ∈ K by rw [ray_model h hx]; exact hK⟩

def size (G : Point n → ℝ) (q : Jet n) :=
  |q.2.2.1| + ‖q.2.2.2.1‖ + |eval G q| + ∑ i, ∑ j, |q.2.2.2.2 i j|

theorem size_bound (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ G Ω)
    (hc : IsCompact J) (hj : J ⊆ domain Ω) :
    ∃ B ≥ 0, ∀ q ∈ J, size G q ≤ B := by
  have hs : ContinuousOn (size G) J := by
    have h : ContinuousOn (eval G) J := (eval_smooth ho hg).continuousOn.mono hj
    unfold size
    fun_prop
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hs
  exact ⟨max 0 B,le_max_left _ _,fun q h =>
    ((Real.le_norm_self _).trans (hB q h)).trans (le_max_right _ _)⟩

end EK

end ParabolicCurvature.Analysis
