import RamseyWelchExterior
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos77WelchGraph

open Erdos77TripleEnergy (total)
open Erdos77WelchExterior (outside exteriorPair exteriorFour)
open scoped BigOperators

private theorem total_fin (n : ℕ) (f : ℕ → ℤ) : total n f=∑ i : Fin n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Fin.sum_univ_castSucc]; exact congrArg (fun z => z+f n) ih

private theorem measured_card {n : ℕ} {P : Fin n → Prop} [DecidablePred P] {f : ℕ → ℤ}
    (h : ∀x : Fin n, f x=if P x then 1 else 0) :
    total n f=((Finset.univ.filter P).card:ℤ) := by
  rw [total_fin,←Finset.sum_boole]
  exact Finset.sum_congr rfl fun x _ => h x

private theorem erase_indicator (pins : List ℕ) (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    outside pins (fun z => if P z then 1 else 0) x =
      (if x∉pins ∧ P x then 1 else 0) := by
  induction pins with
  | nil => simp [outside]
  | cons a rest ih =>
    by_cases h : a=x
    · subst a; simp [outside]
    · simp [outside,h,Ne.symm h,ih]

private def table {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i x : ℕ) : Bool :=
  if hi : i<n then if hx : x<n then decide (G.Adj ⟨i,hi⟩ ⟨x,hx⟩) else false else false

private theorem table_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i x : Fin n) :
    table G i x=decide (G.Adj i x) := by simp [table,i.isLt,x.isLt]

/-- The prescribed two adjacencies or nonadjacencies, excluding both pins. -/
def pairClass {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) (p q : Bool) :
    Finset (Fin n) := Finset.univ.filter fun x =>
      x≠i ∧ x≠j ∧ p=decide (G.Adj i x) ∧ q=decide (G.Adj j x)

/-- The four prescribed adjacencies or nonadjacencies, excluding all four pins. -/
def fourClass {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j k l : Fin n)
    (p q r s : Bool) : Finset (Fin n) := Finset.univ.filter fun x =>
      x≠i ∧ x≠j ∧ x≠k ∧ x≠l ∧ p=decide (G.Adj i x) ∧ q=decide (G.Adj j x) ∧
        r=decide (G.Adj k x) ∧ s=decide (G.Adj l x)

theorem pair_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j : Fin n) (p q : Bool) :
    exteriorPair n (table G) i j p q=((pairClass G i j p q).card:ℤ) := by
  apply measured_card
  intro x
  let P (z : ℕ) := p=table G i z ∧ q=table G j z
  change outside [(i:ℕ),j] (fun z => if P z then 1 else 0) x=_
  rw [erase_indicator]
  simp [P,table_fin,Fin.ext_iff,and_assoc]

theorem four_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i j k l : Fin n)
    (p q r s : Bool) : exteriorFour n (table G) i j k l p q r s=((fourClass G i j k l p q r s).card:ℤ) := by
  apply measured_card
  intro x
  let P (z : ℕ) := p=table G i z ∧ q=table G j z ∧ r=table G k z ∧ s=table G l z
  change outside [(i:ℕ),j,k,l] (fun z => if P z then 1 else 0) x=_
  rw [erase_indicator]
  simp [P,table_fin,Fin.ext_iff,and_assoc]

/-- Every native finite graph has an oversized mixed pair or mixed four-pin
class after excluding loops and all pins. In the second case 0,1 are present. -/
theorem graph_pair_or_four {n : ℕ} (hn : 9≤n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : ℤ) (hL : 0≤L) (large : 4*((L+64)*(L+64))≤(n:ℤ)) :
    (∃ i j : Fin n, i≠j ∧ ∃p q, (n:ℤ)+L < 4*((pairClass G i j p q).card:ℤ)) ∨
    (∃ u v : Fin n, 2≤u.val ∧ 2≤v.val ∧ u≠v ∧ ∃p q r s,
      (n:ℤ)+L<16*((fourClass G ⟨0,by omega⟩ u ⟨1,by omega⟩ v p q r s).card:ℤ)) := by
  rcases Erdos77WelchExterior.pair_or_four hn (table G) L hL large with two|four
  · obtain ⟨i,hi,j,hj,ne,p,q,h⟩:=two
    let u : Fin n:=⟨i,hi⟩
    let v : Fin n:=⟨j,hj⟩
    refine Or.inl ⟨u,v,fun e => ne (congrArg Fin.val e),p,q,?_⟩
    rw [←pair_card]
    exact h
  · obtain ⟨i,hi,j,hj,ne,p,q,r,s,h⟩:=four
    let u : Fin n:=⟨i+2,by omega⟩
    let v : Fin n:=⟨j+2,by omega⟩
    have uv : u≠v := by
      intro e
      have h : i+2=j+2 := congrArg Fin.val e
      omega
    refine Or.inr ⟨u,v,by dsimp [u]; omega,by dsimp [v]; omega,uv,p,q,r,s,?_⟩
    rw [←four_card]
    exact h

end Erdos77WelchGraph

#print axioms Erdos77WelchGraph.pair_card
#print axioms Erdos77WelchGraph.four_card
#print axioms Erdos77WelchGraph.graph_pair_or_four
