import ParabolicCurvature.SpectralPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta

/-! # The elementary invariants over the complex numbers -/

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace ParabolicCurvature.Invariants

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000


open Finset MvPolynomial

variable {n : ℕ}

def embed (x : Fin n → ℝ) : Fin n → ℂ := fun i ↦ x i

def elem (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ eval x (esymm (Fin n) ℂ (i.val+1))

theorem elem_embed (x : Fin n → ℝ) :
    elem (embed x) = embed (elementaryInvariants x) := by
  ext i : 1
  simp [elem,embed,esymm,elementaryInvariants,ChristoffelMinkowski.pk]

theorem elem_eq (x : Fin n → ℂ) (i : Fin n) :
    elem x i = (Finset.univ.val.map x).esymm (i.val+1) := by
  rw [elem,← aeval_eq_eval x,aeval_esymm_eq_multiset_esymm]

theorem elem_surj (z : Fin n → ℂ) : ∃ x, elem x = z := by
  classical
  let c (k : ℕ) := if h : 0 < k ∧ k ≤ n then z ⟨k-1,by omega⟩ else 1
  let p : Polynomial ℂ := ∑ i ∈ Finset.range (n+1),
    Polynomial.C ((-1)^(n-i)*c (n-i)) * Polynomial.X^i
  have hc (i : ℕ) : p.coeff i = if i < n+1 then (-1)^(n-i)*c (n-i) else 0 := by
    simp only [p,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
    simp
  have hl : p.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [hc,ite_eq_right (by omega)]
  have he : p.coeff n = 1 := by simp [hc,c]
  have hm := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hl he
  have hd := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hl (by simp [he])
  have hs := IsAlgClosed.splits p
  have hn : p.roots.card = n := hs.natDegree_eq_card_roots.symm.trans hd
  let e : Fin n ≃ p.roots := (Fintype.equivOfCardEq (by simp [hn]))
  let x : Fin n → ℂ := fun i ↦ (e i).fst
  have hx : Finset.univ.val.map x = p.roots := by
    change Multiset.map ((fun b : p.roots ↦ b.fst) ∘ e) _ = _
    rw [← Multiset.map_map,Multiset.map_univ_val_equiv,Multiset.map_univ_coe]
  refine ⟨x,?_⟩
  ext i : 1
  rw [elem_eq,hx]
  have h := Polynomial.coeff_eq_esymm_roots_of_splits hs (k:=n-(i.val+1))
    (by rw [hd]; omega)
  rw [hc,ite_eq_left (by omega),hd,Nat.sub_sub_self (by omega),hm.leadingCoeff,one_mul] at h
  have hz : c (i.val+1) = z i := by simp [c,i.isLt]
  rw [hz] at h
  exact mul_left_cancel₀ (by simp) h.symm

theorem poly_smooth (p : MvPolynomial (Fin n) ℂ) :
    ContDiff ℂ ∞ (fun x : Fin n → ℂ ↦ eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (contDiff_apply ℂ _ i)

theorem poly_factor {p : MvPolynomial (Fin n) ℂ}
    (hp : ∀ x : Fin n → ℂ, ∀ σ : Equiv.Perm (Fin n), eval (x ∘ σ) p = eval x p) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ x, eval (elem x) q = eval x p := by
  have hs : p.IsSymmetric := fun σ ↦ MvPolynomial.funext fun x ↦ by rw [eval_rename,hp]
  obtain ⟨q,hq⟩ := esymmAlgHom_surjective ℂ (Fintype.card_fin n).le ⟨p,hs⟩
  refine ⟨q,fun x ↦ ?_⟩
  have he : (fun i : Fin n ↦ aeval x (esymm (Fin n) ℂ (i.val+1))) = elem x := by
    funext i
    rw [aeval_eq_eval]
    rfl
  have ha : (esymmAlgHom (Fin n) ℂ n q).val = p := congrArg Subtype.val hq
  rw [← ha,esymmAlgHom_apply,← aeval_eq_eval x,← AlgHom.comp_apply,comp_aeval,he,aeval_eq_eval]

end ParabolicCurvature.Invariants
