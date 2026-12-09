import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

namespace WilsonCRT
open Finset

/-- In an ordered triple of residues modulo three, one forward difference
is zero or one. Two forward steps of minus one compose to plus one. -/
theorem forward_pair_mod_three (x y z : ℕ) :
    (y%3=x%3 ∨ y%3=(x+1)%3) ∨
    (z%3=y%3 ∨ z%3=(y+1)%3) ∨
    (z%3=x%3 ∨ z%3=(x+1)%3) := by omega

/-- Among k+1 indexed representatives in [0,H], two in the same bucket
have a forward difference zero or one modulo three. Both natural differences
are included, so the user can take whichever orientation is positive. -/
theorem short_good_pair_three {k H : ℕ} (hk : 2 ≤ k) (x : ℕ → ℕ)
    (inside : ∀ i ≤ k,x i ≤ H) :
    ∃ i j : ℕ, i < j ∧ j ≤ k ∧
      (x j%3=x i%3 ∨ x j%3=(x i+1)%3) ∧
      (k/2)*(x j-x i) ≤ H ∧ (k/2)*(x i-x j) ≤ H := by
  classical
  let t := k/2
  let L := H/t+1
  have tpos : 0 < t := by dsimp [t]; omega
  have Lpos : 0 < L := Nat.succ_pos _
  have cover : H < t*L := Nat.lt_mul_div_succ H tpos
  let fn (i : ℕ) := x i/L
  have maps : ∀ i ∈ range (k+1),fn i ∈ range t := by
    intro i hi
    have le : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul Lpos).2 ((inside i le).trans_lt cover))
  have cells : (range t).card*2 < (range (k+1)).card := by simp only [card_range,t]; omega
  obtain ⟨v,_,large⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps cells
  let F := (range (k+1)).filter (fun i => fn i=v)
  have many : 3 ≤ F.card := large
  obtain ⟨T,sub,card⟩ := Finset.exists_subset_card_eq many
  let ord := T.orderEmbOfFin card
  have idx (a : Fin 3) : ord a ≤ k ∧ fn (ord a)=v := by
    have h := mem_filter.mp (sub (T.orderEmbOfFin_mem card a))
    exact ⟨Nat.le_of_lt_succ (mem_range.mp h.1),h.2⟩
  have clustered (a b : Fin 3) : t*(x (ord b)-x (ord a)) ≤ H := by
    have eq : x (ord a)/L=x (ord b)/L := (idx a).2.trans (idx b).2.symm
    have ha := Nat.mod_add_div (x (ord a)) L
    have hb := Nat.mod_add_div (x (ord b)) L
    rw [eq] at ha
    have rem := Nat.mod_lt (x (ord b)) Lpos
    have short : x (ord b)-x (ord a) < L := by omega
    exact (Nat.mul_le_mul_left t (Nat.le_of_lt_succ short)).trans (Nat.mul_div_le H t)
  have package (a b : Fin 3) (lt : a < b)
      (good : x (ord b)%3=x (ord a)%3 ∨ x (ord b)%3=(x (ord a)+1)%3) :
      ∃ i j : ℕ, i < j ∧ j ≤ k ∧ (x j%3=x i%3 ∨ x j%3=(x i+1)%3) ∧
        (k/2)*(x j-x i) ≤ H ∧ (k/2)*(x i-x j) ≤ H :=
    ⟨ord a,ord b,ord.strictMono lt,(idx b).1,good,clustered a b,clustered b a⟩
  rcases forward_pair_mod_three (x (ord 0)) (x (ord 1)) (x (ord 2)) with h | h | h
  · exact package 0 1 (by decide) h
  · exact package 1 2 (by decide) h
  · exact package 0 2 (by decide) h

#print axioms forward_pair_mod_three
#print axioms short_good_pair_three
end WilsonCRT
