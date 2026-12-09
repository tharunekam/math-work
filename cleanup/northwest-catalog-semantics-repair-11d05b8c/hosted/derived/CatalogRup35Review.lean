import CatalogRupCore

/-!
A data-layout-independent wrapper around the already checked positive-RUP
soundness theorem. Neither the decoder nor the table construction is trusted:
they supply terms consumed by the proved checker and checked computations.
-/

namespace Packing35.CatalogRupReview
open Packing35.CatalogRupCore

inductive NatTrie where
  | leaf (value : Nat)
  | fork (even odd : NatTrie)

def NatTrie.get : NatTrie → Nat → Nat
  | .leaf value, _ => value
  | .fork even odd, i =>
      if i % 2 = 0 then even.get (i / 2) else odd.get (i / 2)

def decodeClause (n : Nat) : Clause :=
  (unpack 13 (n >>> 16) (n % 65536)).map fun x => (x / 2, x % 2 == 1)

def decodeHints (n : Nat) : List Nat := unpack 17 (n >>> 16) (n % 65536)

def step (db : Nat → Clause) (hints : Nat → List Nat) (i : Nat) : Bool :=
  go db i (hints i) (start (db i))

theorem step_sound {db : Nat → Clause} {hints : Nat → List Nat} {i : Nat}
    (good : step db hints i = true) (v : Nat → Bool)
    (h : ∀ j < i, (db j).eval v = true) : (db i).eval v = true := by
  by_contra fail
  apply go_sound db i v h (hints i) (start (db i)) _ good
  apply denied_start
  intro l hl eq
  exact fail (List.any_eq_true.mpr ⟨l, hl, by simpa using eq⟩)

theorem impossible {db : Nat → Clause} {hints : Nat → List Nat}
    {m count : Nat} (ran : scan (step db hints) m count = true)
    (last : db (m + count - 1) = []) (nonzero : 0 < count) : Impossible db m := by
  intro v init
  have loop : ∀ i, i < m + count → (db i).eval v = true := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i inner =>
      intro limit
      by_cases hi : i < m
      · exact init _ hi
      · apply step_sound (scan_at ran (i := i) (by omega) limit) v
        intro j hj
        exact inner j hj (by omega)
  have end_ := loop (m + count - 1) (by omega)
  simp [last, Std.Sat.CNF.Clause.eval] at end_

#print axioms step_sound
#print axioms impossible
end Packing35.CatalogRupReview
