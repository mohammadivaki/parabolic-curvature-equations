import ParabolicCurvature.CurvedEvolve
import ParabolicCurvature.DeSitterGraph
import ParabolicCurvature.GraphSlab

/-! # Principal frames on the polar quadrics -/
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

abbrev Coord (n : ℕ) := Fin n → ℝ
abbrev FrameSpace (n : ℕ) := ℝ × Coord n
abbrev QuadForm (n : ℕ) := Ambient (n+1) →L[ℝ] Ambient (n+1) →L[ℝ] ℝ

def form (n : ℕ) (μ : ℝ) : QuadForm n :=
  let v := innerSL ℝ (RoundSphere.pole n).val
  let B : QuadForm n := innerSL ℝ
  B + ((μ-1) • v).smulRight v

theorem form_apply (μ : ℝ) (v w : Ambient (n+1)) :
    form n μ v w = quad μ v w := rfl

theorem form_sym (μ : ℝ) (v w : Ambient (n+1)) :
    form n μ v w = form n μ w v := by
  rw [form_apply,form_apply,quad,quad,real_inner_comm v w]
  ring

structure Model (Z : Geometry n m a b) where
  K : ℝ
  μ : ℝ
  curv : K = 1 ∨ K = -1
  sign : μ * m.σ = K
  metric : ∀ v w, Z.metric v w = form n μ v w
  pos : ∀ s : Ambient n → ℝ, ∀ x : Directions n, form n μ (Z.graph s x.val) (Z.graph s x.val) = K
  tangent : ∀ s : Ambient n → ℝ, ∀ x : Directions n, form n μ (Z.graph s x.val) (Z.normal s x.val) = 0

def Model.B (Q : Model Z) : QuadForm n := form n Q.μ

theorem Model.sym (Q : Model Z) (v w) : Q.B v w = Q.B w v := form_sym _ _ _

theorem Model.K_sq (Q : Model Z) : Q.K * Q.K = 1 := by
  rcases Q.curv with h|h <;> rw [h] <;> norm_num

theorem Model.σ_sq (Q : Model Z) : m.σ * m.σ = 1 := by
  cases m <;> norm_num [CurvedLaw.σ]

theorem Model.position_derivative (Q : Model Z) (h : Z.At s x) {k : Ambient n}
    (hk : k ∈ Tangent x) :
    Q.B (Z.graph s x.val) (fderiv ℝ (Z.graph s) x.val k) = 0 := by
  obtain ⟨c,hc,hd⟩ := InitialSphere.tangent x k
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hk)
  let Y := fun r => Z.graph s (c r).val
  have he : HasDerivAt Y (fderiv ℝ (Z.graph s) x.val k) 0 := by
    have hh : HasFDerivAt (Z.graph s) (fderiv ℝ (Z.graph s) x.val) (c 0).val := by
      rw [hc]; exact (diff h.smooth_graph).hasFDerivAt
    exact hh.comp_hasDerivAt (f := fun r => (c r).val) 0 hd
  have hh : (fun r => Q.B (Y r) (Y r)) =ᶠ[𝓝 0] fun _ => Q.K :=
    Eventually.of_forall fun r => Q.pos s (c r)
  have heq := D_congr (1:ℝ) hh
  rw [D_pair _ _ he.differentiableAt he.differentiableAt,D_const,D,he.hasFDerivAt.fderiv] at heq
  have he' : Y 0 = Z.graph s x.val := by simp [Y,hc]
  simp only [ContinuousLinearMap.toSpanSingleton_apply,one_smul,he'] at heq
  rw [Q.sym (fderiv ℝ (Z.graph s) x.val k)] at heq
  linarith

structure PrincipalBasis (Q : Model Z) (s : Ambient n → ℝ) (x : Directions n)
    (κ : Coord n) where
  regular : Z.At s x
  d : Fin n → Tangent x
  orth : ∀ i j, Q.B (fderiv ℝ (Z.graph s) x.val (d i).val)
    (fderiv ℝ (Z.graph s) x.val (d j).val) = Chart.δ i j
  principal : ∀ i, fderiv ℝ (Z.normal s) x.val (d i).val =
    κ i • fderiv ℝ (Z.graph s) x.val (d i).val

theorem Model.basis (Q : Model Z) (ht : Z.Tilt R) (hκ : Z.Principal R)
    (hs : Newton.Smooth s) (hz : data s x.val ∈ R.Ω) (hr : s x.val ∈ Icc a b) :
    Nonempty (PrincipalBasis Q s x (R.κ (data s x.val))) := by
  obtain ⟨d,h,h'⟩ := hκ s hs x hz hr
  exact ⟨⟨Geometry.At.of_jet ht hs hz hr,d,fun i j =>
    (Q.metric _ _).symm.trans (h i j),h'⟩⟩

namespace PrincipalBasis
variable {Q : Model Z} {κ : Coord n} (P : PrincipalBasis Q s x κ)

def E (i : Fin n) := fderiv ℝ (Z.graph s) x.val (P.d i).val

theorem inner (i j) : Q.B (P.E i) (P.E j) = Chart.δ i j := P.orth i j

theorem axis (i) : Q.B (Z.graph s x.val) (P.E i) = 0 :=
  Q.position_derivative P.regular (P.d i).prop

theorem perp (i) : Q.B (Z.normal s x.val) (P.E i) = 0 :=
  (Q.metric _ _).symm.trans (P.regular.orthogonal (P.d i).prop)

theorem expand (v : Ambient (n+1)) :
    v = (∑ i, Q.B (P.E i) v • P.E i) +
      (m.σ * Q.B (Z.normal s x.val) v) • Z.normal s x.val +
      (Q.K * Q.B (Z.graph s x.val) v) • Z.graph s x.val := by
  let X := Z.graph s x.val
  let N := Z.normal s x.val
  let L : Ambient (n+1) →L[ℝ] Coord n × ℝ × ℝ :=
    (ContinuousLinearMap.pi fun i => Q.B (P.E i)).prod ((Q.B N).prod (Q.B X))
  have hs : Q.B X N = 0 := Q.tangent s x
  have hu : Q.B N N = m.σ := (Q.metric _ _).symm.trans P.regular.unit
  have hX : Q.B X X = Q.K := Q.pos s x
  have hNX : Q.B N X = 0 := (Q.sym _ _).trans hs
  have he (i) : Q.B (P.E i) N = 0 := (Q.sym _ _).trans (P.perp i)
  have hf (i) : Q.B (P.E i) X = 0 := (Q.sym _ _).trans (P.axis i)
  have h (c : Coord n) (r w : ℝ) :
      L ((∑ i, c i • P.E i) + (m.σ*r) • N + (Q.K*w) • X) = (c,r,w) := by
    have hr : m.σ * r * m.σ = r := by rw [mul_right_comm,Q.σ_sq,one_mul]
    have hw : Q.K * w * Q.K = w := by rw [mul_right_comm,Q.K_sq,one_mul]
    refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ ?_)
    · change Q.B (P.E j) _ = c j
      simp [map_sum,he,hf,P.inner,Chart.δ]
    · change Q.B N _ = r
      have hh (i) : Q.B N (P.E i) = 0 := P.perp i
      simp [map_sum,hh,hNX,hu,hr]
    · change Q.B X _ = w
      have hh (i) : Q.B X (P.E i) = 0 := P.axis i
      simp [map_sum,hh,hs,hX,hw]
  have hdim : Module.finrank ℝ (Ambient (n+1)) = Module.finrank ℝ (Coord n × ℝ × ℝ) := by
    simp [Ambient,Coord,Module.finrank_prod]
  have hi : Function.Injective L.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
      (fun z => ⟨_,h z.1 z.2.1 z.2.2⟩)
  exact hi (h _ _ _).symm

end PrincipalBasis

end ParabolicCurvature.Analysis.Polar
