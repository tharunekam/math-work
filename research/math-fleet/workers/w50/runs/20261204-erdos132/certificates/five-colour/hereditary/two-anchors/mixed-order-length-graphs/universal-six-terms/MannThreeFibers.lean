import MannBlocks
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Notation

open Finset
open scoped BigOperators ComplexConjugate Classical

namespace Erdos132.ThreeFibers

def Regular (L : Fin 3 → ℂ) : Prop :=
  (∀ i, ‖L i‖=1) ∧ ∀ i j, i≠j → L i+L j≠0 ∧ ‖L i+L j‖≠1

def Varies (L : Fin 3 → ℂ) : Prop := ∃ i j,L i^30≠L j^30

private theorem prod_conj {a : ℂ} (h : ‖a‖=1) : a*conj a=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h,one_pow,Complex.ofReal_one]

/-- A nonzero sum of two unit complex numbers determines their product,
and consequently their unordered pair. -/
theorem unordered_pair {a b c d : ℂ} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hc : ‖c‖=1) (hd : ‖d‖=1) (nz : a+b≠0) (eq : a+b=c+d) : a=c ∨ a=d := by
  have conjugate := congrArg conj eq
  simp only [map_add] at conjugate
  have p : a*b*(conj a+conj b)=a+b := by
    linear_combination b*(prod_conj ha)+a*(prod_conj hb)
  have q : c*d*(conj c+conj d)=c+d := by
    linear_combination d*(prod_conj hc)+c*(prod_conj hd)
  have nonzero : conj a+conj b≠0 := by
    intro bad
    apply nz
    apply (starRingEnd ℂ).injective
    simpa only [map_add,map_zero] using bad
  have product : a*b=c*d := by
    apply mul_right_cancel₀ nonzero
    calc
      _ = a+b := p
      _ = c+d := eq
      _ = _ := by rw [conjugate,q]
  have root : (a-c)*(a-d)=0 := by linear_combination a*eq-product
  exact (mul_eq_zero.mp root).imp sub_eq_zero.mp sub_eq_zero.mp

private theorem short {I : Type*} [DecidableEq I] (s : Finset I) (bound : s.card≤2) :
    s=∅ ∨ (∃ u,s={u}) ∨ ∃ u v,u≠v ∧ s={u,v} := by
  rcases Nat.lt_trichotomy s.card 1 with lt|one|gt
  · exact Or.inl (card_eq_zero.mp (by omega))
  · exact Or.inr (.inl (card_eq_one.mp one))
  · exact Or.inr (.inr (card_eq_two.mp (by omega)))

private theorem smallTag (A : Fin 3 → ℂ) (h : Varies A) (v : ℂ) :
    (univ.filter (fun i => A i^30=v)).card ≤ 2 := by
  let s := univ.filter (fun i => A i^30=v)
  have proper : s≠univ := by
    intro e
    obtain ⟨i,j,diff⟩ := h
    have force (k : Fin 3) := Finset.mem_filter.mp (show k∈s from e ▸ Finset.mem_univ _)
    exact diff ((force i).2.trans (force j).2.symm)
  have strict := card_lt_card (lt_of_le_of_ne (s.subset_univ) proper)
  simp only [card_univ,Fintype.card_fin] at strict
  exact Nat.le_of_lt_succ strict

/-- Every surviving nonconstant tag class matches actual unit terms, including
when its two rows have repeated entries or one tag contains two terms. -/
theorem matches (L R : Fin 3 → ℂ) (lr : Regular L) (rr : Regular R)
    (lv : Varies L) (rv : Varies R)
    (sums : ∀ v : ℂ, (∑ i,if L i^30=v then L i else 0) =
      ∑ j,if R j^30=v then R j else 0) (i : Fin 3) : ∃ j,L i=R j := by
  let S := univ.filter (fun k => L k^30=L i^30)
  let T := univ.filter (fun k => R k^30=L i^30)
  have hi : i∈S := by simp [S]
  have bal : (∑ k ∈ S,L k) = ∑ k ∈ T,R k := by
    simpa only [S,T,sum_filter] using sums (L i^30)
  have smallL := smallTag L lv (L i^30)
  have split : S={i} ∨ ∃ k,i≠k ∧ S={i,k} := by
    rcases short S smallL with emp|one|two
    · simp [emp] at hi
    · obtain ⟨u,su⟩ := one
      have e : i=u := by simpa [su] using hi
      exact .inl (by simpa only [e] using su)
    · obtain ⟨u,v,uv,eq⟩ := two
      have ii : i=u ∨ i=v := by simpa [eq] using hi
      rcases ii with rfl|rfl
      · exact .inr ⟨v,uv,eq⟩
      · exact .inr ⟨u,uv.symm,by simpa [Finset.pair_comm] using eq⟩
  rcases split with one|⟨k,ik,two⟩
  · rcases short T (smallTag R rv _) with empty|⟨u,h⟩|⟨u,v,uv,h⟩
    · have e : L i=0 := by simpa [one,empty] using bal
      have no := lr.1 i
      simp [e] at no
    · exact ⟨u,by simpa [one,h] using bal⟩
    · have e : L i=R u+R v := by simpa [one,h,uv] using bal
      exact ((rr.2 u v uv).2 (by rw [←e,lr.1])).elim
  · rcases short T (smallTag R rv _) with empty|⟨u,h⟩|⟨u,v,uv,h⟩
    · exact ((lr.2 i k ik).1 (by simpa [two,empty,ik] using bal)).elim
    · have e : L i+L k=R u := by simpa [two,h,ik] using bal
      exact ((lr.2 i k ik).2 (by rw [e,rr.1])).elim
    · have e : L i+L k=R u+R v := by simpa [two,h,ik,uv] using bal
      rcases unordered_pair (lr.1 i) (lr.1 k) (rr.1 u) (rr.1 v) (lr.2 i k ik).1 e with j|j
      · exact ⟨u,j⟩
      · exact ⟨v,j⟩

theorem matches_of_rational_relation {n : ℕ} (hn : 0<n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (L R : Fin 3 → ℂ) (lh : ∀ i,L i^n=1) (rh : ∀ i,R i^n=1) (lv : Varies L) (rv : Varies R)
    (lr : Regular L) (rr : Regular R) (same : (∑ i,L i)=∑ i,R i) :
    ∀ i,∃ j,L i=R j := by
  have p : Mann.primeProduct 6=30 := by decide
  apply matches L R lr rr lv rv
  intro v
  simpa only [p] using Mann.row_sums hn hz L R lh rh same 6 (by simp) v

end Erdos132.ThreeFibers

#print axioms Erdos132.ThreeFibers.unordered_pair
#print axioms Erdos132.ThreeFibers.matches
#print axioms Erdos132.ThreeFibers.matches_of_rational_relation
