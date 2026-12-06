import BisectorCounting

namespace Erdos132.TransposedPairs
open Finset
open scoped Classical

/-- The map exchanges both members of an unordered two-element set. -/
def transposes {α : Type*} [DecidableEq α] (f : α → α) (P : Finset α) : Prop :=
  ∃ a b : α, a≠b ∧ P={a,b} ∧ f a=b ∧ f b=a

private theorem orbit {α : Type*} [DecidableEq α] {f : α → α} {P : Finset α}
    (swap : transposes f P) {x} (hx : x ∈ P) : P={x,f x} ∧ f x ≠ x := by
  obtain ⟨a,b,ab,rfl,fa,fb⟩ := swap
  rcases mem_insert.mp hx with ha|hb
  · rw [ha,fa]
    exact ⟨rfl,ab.symm⟩
  · have xb := mem_singleton.mp hb
    rw [xb,fb]
    exact ⟨pair_comm _ _,ab⟩

/-- Two-cycles of a single map are disjoint, and they avoid all fixed sites.
The map need only be an involution on the selected pairs. -/
theorem bound {α : Type*} [DecidableEq α] (A F : Finset α) (E : Finset (Finset α))
    (f : α → α) (inside : ∀ P ∈ E, P ∈ A.powersetCard 2)
    (swap : ∀ P ∈ E, transposes f P) (fixed_in : F ⊆ A) (fixed : ∀ x ∈ F, f x=x) :
    2*E.card + F.card ≤ A.card := by
  classical
  have dis : (E : Set (Finset α)).PairwiseDisjoint (fun P => P) := by
    intro P hP Q hQ neq
    apply disjoint_left.mpr
    intro x hx hy
    exact neq ((orbit (swap P hP) hx).1.trans (orbit (swap Q hQ) hy).1.symm)
  have avoid : E.biUnion (fun P => P) ⊆ A \ F := by
    intro x hx
    obtain ⟨P,hP,hx⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨(mem_powersetCard.mp (inside P hP)).1 hx,
      fun hF => (orbit (swap P hP) hx).2 (fixed x hF)⟩
  have twice : (E.biUnion (fun P => P)).card=2*E.card := by
    rw [card_biUnion dis]
    calc
      _ = ∑ _P ∈ E, 2 := sum_congr rfl (fun P hP => (mem_powersetCard.mp (inside P hP)).2)
      _ = _ := by simp [Nat.mul_comm]
  have le := card_le_card avoid
  rw [twice] at le
  have ar := card_sdiff_add_card_eq_card fixed_in
  omega

end Erdos132.TransposedPairs
#print axioms Erdos132.TransposedPairs.bound
