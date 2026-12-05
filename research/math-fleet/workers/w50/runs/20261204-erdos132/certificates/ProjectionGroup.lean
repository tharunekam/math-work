module
public import ProjectionCell
public section
namespace Erdos132.Coverage.ProjectionGroup
open Erdos132.Coverage Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProfileMask

structure Key where
  k : Nat
  pair : Bool
  base : Nat
  first : Nat
  shade : Fin 4

/-- Fieldwise equality keeps all Boolean reductions visible to importing modules. -/
@[expose] def sameKey (a b : Key) : Bool :=
  decide (a.k=b.k) && decide (a.pair=b.pair) && decide (a.base=b.base) &&
    decide (a.first=b.first) && decide (a.shade=b.shade)

theorem sameKey_iff (a b : Key) : sameKey a b = true ↔ a=b := by
  cases a
  cases b
  simp [sameKey,Key.mk.injEq,and_assoc]

@[expose] def key (c : Cell) : Key :=
  ⟨c.k,c.pair,c.base,if c.pair then c.first else 0,if c.pair then c.shade else 0⟩

@[expose] def value (c : Cell) : Nat := if c.pair then c.second else c.first

structure Group where
  signature : Key
  bits : Nat
  cells : List Cell

@[expose] def good (g : Group) : Bool :=
  g.cells.all (fun c => check c && sameKey (key c) g.signature) &&
    decide (unionMask (fun c => 2^value c) g.cells = g.bits)

/-- A set bit yields a checked geometric obstruction with precisely the
advertised signature and precisely the indicated next profile. -/
theorem bit_sound (g : Group) (h : good g = true) (y : Nat) (bit : g.bits.testBit y = true) :
    ∃ c ∈ g.cells, check c = true ∧ key c = g.signature ∧ value c = y := by
  obtain ⟨hc,hm⟩ := Bool.and_eq_true_iff.mp h
  have correct := of_decide_eq_true hm
  rw [←correct] at bit
  obtain ⟨c,mem,hit⟩ := hit_of_union (fun c : Cell => 2^value c) g.cells y bit
  obtain ⟨checked,signature⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc c mem)
  exact ⟨c,mem,checked,(sameKey_iff _ _).mp signature,of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using hit)⟩

theorem checked_flatten (pages : List (List Group))
    (h : pages.all (fun p => p.all good) = true) : pages.flatten.all good = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨p,hp,mem⟩ := List.mem_flatten.mp hg
  exact List.all_eq_true.mp (List.all_eq_true.mp h p hp) g mem

end Erdos132.Coverage.ProjectionGroup
#print axioms Erdos132.Coverage.ProjectionGroup.bit_sound
#print axioms Erdos132.Coverage.ProjectionGroup.checked_flatten
