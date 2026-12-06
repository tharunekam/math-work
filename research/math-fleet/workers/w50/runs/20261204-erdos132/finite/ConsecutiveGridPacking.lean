import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos132.ConsecutiveGridPacking

open Finset
open scoped Classical

/-- Two increasing coordinate ranks have bounded total variation. At
least half of the steps are simultaneously short in both coordinates. -/
theorem half_short {ι : Type*} (I : Finset ι) (x y : ι → ℕ) (H M : ℕ)
    (pos : 0<H) (cutoff : 4*M≤I.card*H)
    (xs : ∑ i ∈ I, x i ≤ M) (ys : ∑ i ∈ I, y i ≤ M) :
    I.card ≤ 2*(I.filter (fun i => x i≤H ∧ y i≤H)).card := by
  classical
  let good (i : ι) := x i≤H ∧ y i≤H
  let B := I.filter (fun i => ¬good i)
  have large (i : ι) (hi : i∈B) : H ≤ x i+y i := by
    have no : ¬(x i≤H ∧ y i≤H) := (mem_filter.mp hi).2
    omega
  have mass : B.card*H ≤ 2*M := by
    calc
      B.card*H = ∑ _i ∈ B, H := by simp
      _ ≤ ∑ i ∈ B, (x i+y i) := sum_le_sum large
      _ ≤ ∑ i ∈ I, (x i+y i) := sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ 2*M := by rw [sum_add_distrib]; omega
  have twice : H*(2*B.card) ≤ H*I.card := by nlinarith only [mass,cutoff]
  have less := Nat.le_of_mul_le_mul_left twice pos
  have total := card_filter_add_card_filter_not (s:=I) good
  change (I.filter good).card+B.card=I.card at total
  change I.card ≤ 2*(I.filter good).card
  omega

/-- A collection of finite fibers, each of size at most two, contains at
most twice its number of possible labels. -/
theorem two_to_one {α β : Type*} (S : Finset α) (K : Finset β) (f : α → β)
    (inside : ∀ x∈S, f x∈K) (fibers : ∀ b∈K, (S.filter (fun a => f a=b)).card ≤ 2) :
    S.card ≤ 2*K.card := by
  classical
  calc
    S.card = ∑ b ∈ K, (S.filter (fun a => f a=b)).card := card_eq_sum_card_fiberwise inside
    _ ≤ ∑ _ ∈ K, 2 := sum_le_sum fibers
    _ = 2*K.card := by simp [Nat.mul_comm]

/-- Count translated short edges by their finite rank-grid code. The code
uses the starting ranks and the two positive rank increments. -/
theorem translated {σ ι β : Type*} (T : Finset σ) (I : Finset ι)
    (x y : σ → ι → ℕ) (H M : ℕ) (pos : 0<H) (cutoff : 4*M≤I.card*H)
    (xs : ∀ t∈T, ∑ i ∈ I, x t i≤M) (ys : ∀ t∈T, ∑ i ∈ I, y t i≤M)
    (K : Finset β) (code : σ × ι → β)
    (inside : ∀ t∈T, ∀ i∈I, x t i≤H → y t i≤H → code (t,i)∈K)
    (fibers : ∀ b∈K, ((T ×ˢ I).filter
      (fun p => x p.1 p.2≤H ∧ y p.1 p.2≤H ∧ code p=b)).card ≤ 2) :
    T.card*I.card ≤ 4*K.card := by
  classical
  let F (t : σ) := ({t}:Finset σ) ×ˢ (I.filter (fun i => x t i≤H ∧ y t i≤H))
  let G := T.biUnion F
  have dis : (T : Set σ).PairwiseDisjoint F := by
    intro s _ t _ ne
    apply disjoint_left.mpr
    intro p ps pt
    exact ne (((mem_singleton.mp (mem_product.mp ps).1).symm).trans
      (mem_singleton.mp (mem_product.mp pt).1))
  have elem (p : σ × ι) : p∈G ↔ p.1∈T ∧ p.2∈I ∧ x p.1 p.2≤H ∧ y p.1 p.2≤H := by
    constructor
    · intro h
      obtain ⟨t,ht,mem⟩ := mem_biUnion.mp h
      obtain ⟨first,second⟩ := mem_product.mp mem
      obtain rfl := mem_singleton.mp first
      obtain ⟨hi,small⟩ := mem_filter.mp second
      exact ⟨ht,hi,small⟩
    · rintro ⟨ht,hi,small⟩
      exact mem_biUnion.mpr ⟨p.1,ht,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hi,small⟩⟩⟩
  have low : T.card*I.card ≤ 2*G.card := by
    have h := sum_le_sum (s:=T) (fun t ht => half_short I (x t) (y t) H M pos cutoff (xs t ht) (ys t ht))
    change T.card*I.card ≤ 2*(T.biUnion F).card
    rw [card_biUnion dis]
    simpa [F,Finset.mul_sum] using h
  have high : G.card ≤ 2*K.card := by
    apply two_to_one G K code
    · rintro ⟨t,i⟩ h
      obtain ⟨ht,hi,hx,hy⟩ := (elem _).mp h
      exact inside t ht i hi hx hy
    · intro b hb
      apply le_trans (card_le_card ?_) (fibers b hb)
      intro p hp
      obtain ⟨hg,eq⟩ := mem_filter.mp hp
      obtain ⟨ht,hi,hx,hy⟩ := (elem _).mp hg
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ht,hi⟩,hx,hy,eq⟩
  omega

/-- Substituting a rank cutoff satisfying H·g≤5M in the finite packing
bound gives the cubic bound for g consecutive edges. -/
theorem cubic (g N M H : ℕ)
    (packing : g*N^2 ≤ 4*M^2*H^2) (rounding : H*g ≤ 5*M) :
    g^3*N^2 ≤ 100*M^4 := by
  calc
    g^3*N^2 = (g*N^2)*g^2 := by ring
    _ ≤ (4*M^2*H^2)*g^2 := Nat.mul_le_mul_right _ packing
    _ = 4*M^2*((H*g)*(H*g)) := by ring
    _ ≤ 4*M^2*((5*M)*(5*M)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul rounding rounding)
    _ = 100*M^4 := by ring

end Erdos132.ConsecutiveGridPacking
#print axioms Erdos132.ConsecutiveGridPacking.half_short
#print axioms Erdos132.ConsecutiveGridPacking.translated
#print axioms Erdos132.ConsecutiveGridPacking.cubic
