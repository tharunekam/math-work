import Lean

/- Finite table extraction only. No canonical Root import or geometric theorem.
   Shared definitions and both table bodies are copied verbatim from the
   source hashes recorded in extraction-manifest.json. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace OMA.E107ReachBridge
private abbrev Point := Fin 16

end OMA.E107ReachBridge

namespace OMA.E107ReachCNF
open OMA.E107ReachBridge

private inductive Atom where
  | unused
  | orient (a b c : Point)
  | upper (a c d : Point)
  | lower (a c d : Point)
  | endpoint (a d : Point)
  | five (a d e : Point)
  deriving Inhabited, DecidableEq

private def pairs (n : Nat) := n * (n-1) / 2
private def triples (n : Nat) := n * (n-1) * (n-2) / 6

private def lexTriple (n a b c : Nat) : Nat :=
  triples n - triples (n-a) + (pairs (n-1-a) - pairs (n-b)) + (c-b)

private def shortChainId (a c d : Point) :=
  561 + 2 * (lexTriple 15 a.val (c.val-1) (d.val-1) - 1)

private def endpointId (a d : Point) :=
  1471 + (455 - triples (15-a.val)) + (pairs (14-a.val) - pairs (17-d.val))

private def Atom.index : Atom → Nat
  | .unused => 0
  | .orient a b c => lexTriple 16 a.val b.val c.val
  | .upper a c d => shortChainId a c d
  | .lower a c d => shortChainId a c d + 1
  | .endpoint a d => endpointId a d
  | .five a d e => endpointId a d + (e.val-d.val)

private structure Segment (α : Type) where
  values : List α
  count : Nat
  lookup : Nat → Option α
  length_eq : values.length = count
  lookup_eq : ∀ i, values[i]? = lookup i

private def Segment.leaf {α : Type} (n : Nat) (xs : List α) (hn : xs.length = n) : Segment α :=
  ⟨xs, n, fun i => xs[i]?, hn, fun _ => rfl⟩

private def Segment.join {α : Type} (n : Nat) (l r : Segment α) (hn : l.count + r.count = n) :
    Segment α where
  values := l.values ++ r.values
  count := n
  lookup i := if i < l.count then l.lookup i else r.lookup (i-l.count)
  length_eq := by rw [List.length_append,l.length_eq,r.length_eq,hn]
  lookup_eq i := by
    by_cases hi : i < l.count
    · rw [if_pos hi, List.getElem?_append_left (l.length_eq.symm ▸ hi)]
      exact l.lookup_eq i
    · rw [if_neg hi, List.getElem?_append_right (l.length_eq.symm ▸ Nat.le_of_not_gt hi),
          l.length_eq]
      exact r.lookup_eq _

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem arrayReadOfListEq {α : Type} (a : Array α) (xs : List α) (h : a.toList = xs) (i : Nat) :
    a[i]? = xs[i]? := by rw [← h, Array.getElem?_toList]


namespace Original

private def entries : Array Atom := #[
  .unused, .orient 0 1 2, .orient 0 1 3, .orient 0 1 4, .orient 0 1 5, .orient 0 1 6, .orient 0 1 7, .orient 0 1 8,
  .orient 0 1 9, .orient 0 1 10, .orient 0 1 11, .orient 0 1 12, .orient 0 1 13, .orient 0 1 14, .orient 0 1 15, .orient 0 2 3,
  .orient 0 2 4, .orient 0 2 5, .orient 0 2 6, .orient 0 2 7, .orient 0 2 8, .orient 0 2 9, .orient 0 2 10, .orient 0 2 11,
  .orient 0 2 12, .orient 0 2 13, .orient 0 2 14, .orient 0 2 15, .orient 0 3 4, .orient 0 3 5, .orient 0 3 6, .orient 0 3 7,
  .orient 0 3 8, .orient 0 3 9, .orient 0 3 10, .orient 0 3 11, .orient 0 3 12, .orient 0 3 13, .orient 0 3 14, .orient 0 3 15,
  .orient 0 4 5, .orient 0 4 6, .orient 0 4 7, .orient 0 4 8, .orient 0 4 9, .orient 0 4 10, .orient 0 4 11, .orient 0 4 12,
  .orient 0 4 13, .orient 0 4 14, .orient 0 4 15, .orient 0 5 6, .orient 0 5 7, .orient 0 5 8, .orient 0 5 9, .orient 0 5 10,
  .orient 0 5 11, .orient 0 5 12, .orient 0 5 13, .orient 0 5 14, .orient 0 5 15, .orient 0 6 7, .orient 0 6 8, .orient 0 6 9,
  .orient 0 6 10, .orient 0 6 11, .orient 0 6 12, .orient 0 6 13, .orient 0 6 14, .orient 0 6 15, .orient 0 7 8, .orient 0 7 9,
  .orient 0 7 10, .orient 0 7 11, .orient 0 7 12, .orient 0 7 13, .orient 0 7 14, .orient 0 7 15, .orient 0 8 9, .orient 0 8 10,
  .orient 0 8 11, .orient 0 8 12, .orient 0 8 13, .orient 0 8 14, .orient 0 8 15, .orient 0 9 10, .orient 0 9 11, .orient 0 9 12,
  .orient 0 9 13, .orient 0 9 14, .orient 0 9 15, .orient 0 10 11, .orient 0 10 12, .orient 0 10 13, .orient 0 10 14, .orient 0 10 15,
  .orient 0 11 12, .orient 0 11 13, .orient 0 11 14, .orient 0 11 15, .orient 0 12 13, .orient 0 12 14, .orient 0 12 15, .orient 0 13 14,
  .orient 0 13 15, .orient 0 14 15, .orient 1 2 3, .orient 1 2 4, .orient 1 2 5, .orient 1 2 6, .orient 1 2 7, .orient 1 2 8,
  .orient 1 2 9, .orient 1 2 10, .orient 1 2 11, .orient 1 2 12, .orient 1 2 13, .orient 1 2 14, .orient 1 2 15, .orient 1 3 4,
  .orient 1 3 5, .orient 1 3 6, .orient 1 3 7, .orient 1 3 8, .orient 1 3 9, .orient 1 3 10, .orient 1 3 11, .orient 1 3 12,
  .orient 1 3 13, .orient 1 3 14, .orient 1 3 15, .orient 1 4 5, .orient 1 4 6, .orient 1 4 7, .orient 1 4 8, .orient 1 4 9,
  .orient 1 4 10, .orient 1 4 11, .orient 1 4 12, .orient 1 4 13, .orient 1 4 14, .orient 1 4 15, .orient 1 5 6, .orient 1 5 7,
  .orient 1 5 8, .orient 1 5 9, .orient 1 5 10, .orient 1 5 11, .orient 1 5 12, .orient 1 5 13, .orient 1 5 14, .orient 1 5 15,
  .orient 1 6 7, .orient 1 6 8, .orient 1 6 9, .orient 1 6 10, .orient 1 6 11, .orient 1 6 12, .orient 1 6 13, .orient 1 6 14,
  .orient 1 6 15, .orient 1 7 8, .orient 1 7 9, .orient 1 7 10, .orient 1 7 11, .orient 1 7 12, .orient 1 7 13, .orient 1 7 14,
  .orient 1 7 15, .orient 1 8 9, .orient 1 8 10, .orient 1 8 11, .orient 1 8 12, .orient 1 8 13, .orient 1 8 14, .orient 1 8 15,
  .orient 1 9 10, .orient 1 9 11, .orient 1 9 12, .orient 1 9 13, .orient 1 9 14, .orient 1 9 15, .orient 1 10 11, .orient 1 10 12,
  .orient 1 10 13, .orient 1 10 14, .orient 1 10 15, .orient 1 11 12, .orient 1 11 13, .orient 1 11 14, .orient 1 11 15, .orient 1 12 13,
  .orient 1 12 14, .orient 1 12 15, .orient 1 13 14, .orient 1 13 15, .orient 1 14 15, .orient 2 3 4, .orient 2 3 5, .orient 2 3 6,
  .orient 2 3 7, .orient 2 3 8, .orient 2 3 9, .orient 2 3 10, .orient 2 3 11, .orient 2 3 12, .orient 2 3 13, .orient 2 3 14,
  .orient 2 3 15, .orient 2 4 5, .orient 2 4 6, .orient 2 4 7, .orient 2 4 8, .orient 2 4 9, .orient 2 4 10, .orient 2 4 11,
  .orient 2 4 12, .orient 2 4 13, .orient 2 4 14, .orient 2 4 15, .orient 2 5 6, .orient 2 5 7, .orient 2 5 8, .orient 2 5 9,
  .orient 2 5 10, .orient 2 5 11, .orient 2 5 12, .orient 2 5 13, .orient 2 5 14, .orient 2 5 15, .orient 2 6 7, .orient 2 6 8,
  .orient 2 6 9, .orient 2 6 10, .orient 2 6 11, .orient 2 6 12, .orient 2 6 13, .orient 2 6 14, .orient 2 6 15, .orient 2 7 8,
  .orient 2 7 9, .orient 2 7 10, .orient 2 7 11, .orient 2 7 12, .orient 2 7 13, .orient 2 7 14, .orient 2 7 15, .orient 2 8 9,
  .orient 2 8 10, .orient 2 8 11, .orient 2 8 12, .orient 2 8 13, .orient 2 8 14, .orient 2 8 15, .orient 2 9 10, .orient 2 9 11,
  .orient 2 9 12, .orient 2 9 13, .orient 2 9 14, .orient 2 9 15, .orient 2 10 11, .orient 2 10 12, .orient 2 10 13, .orient 2 10 14,
  .orient 2 10 15, .orient 2 11 12, .orient 2 11 13, .orient 2 11 14, .orient 2 11 15, .orient 2 12 13, .orient 2 12 14, .orient 2 12 15,
  .orient 2 13 14, .orient 2 13 15, .orient 2 14 15, .orient 3 4 5, .orient 3 4 6, .orient 3 4 7, .orient 3 4 8, .orient 3 4 9,
  .orient 3 4 10, .orient 3 4 11, .orient 3 4 12, .orient 3 4 13, .orient 3 4 14, .orient 3 4 15, .orient 3 5 6, .orient 3 5 7,
  .orient 3 5 8, .orient 3 5 9, .orient 3 5 10, .orient 3 5 11, .orient 3 5 12, .orient 3 5 13, .orient 3 5 14, .orient 3 5 15,
  .orient 3 6 7, .orient 3 6 8, .orient 3 6 9, .orient 3 6 10, .orient 3 6 11, .orient 3 6 12, .orient 3 6 13, .orient 3 6 14,
  .orient 3 6 15, .orient 3 7 8, .orient 3 7 9, .orient 3 7 10, .orient 3 7 11, .orient 3 7 12, .orient 3 7 13, .orient 3 7 14,
  .orient 3 7 15, .orient 3 8 9, .orient 3 8 10, .orient 3 8 11, .orient 3 8 12, .orient 3 8 13, .orient 3 8 14, .orient 3 8 15,
  .orient 3 9 10, .orient 3 9 11, .orient 3 9 12, .orient 3 9 13, .orient 3 9 14, .orient 3 9 15, .orient 3 10 11, .orient 3 10 12,
  .orient 3 10 13, .orient 3 10 14, .orient 3 10 15, .orient 3 11 12, .orient 3 11 13, .orient 3 11 14, .orient 3 11 15, .orient 3 12 13,
  .orient 3 12 14, .orient 3 12 15, .orient 3 13 14, .orient 3 13 15, .orient 3 14 15, .orient 4 5 6, .orient 4 5 7, .orient 4 5 8,
  .orient 4 5 9, .orient 4 5 10, .orient 4 5 11, .orient 4 5 12, .orient 4 5 13, .orient 4 5 14, .orient 4 5 15, .orient 4 6 7,
  .orient 4 6 8, .orient 4 6 9, .orient 4 6 10, .orient 4 6 11, .orient 4 6 12, .orient 4 6 13, .orient 4 6 14, .orient 4 6 15,
  .orient 4 7 8, .orient 4 7 9, .orient 4 7 10, .orient 4 7 11, .orient 4 7 12, .orient 4 7 13, .orient 4 7 14, .orient 4 7 15,
  .orient 4 8 9, .orient 4 8 10, .orient 4 8 11, .orient 4 8 12, .orient 4 8 13, .orient 4 8 14, .orient 4 8 15, .orient 4 9 10,
  .orient 4 9 11, .orient 4 9 12, .orient 4 9 13, .orient 4 9 14, .orient 4 9 15, .orient 4 10 11, .orient 4 10 12, .orient 4 10 13,
  .orient 4 10 14, .orient 4 10 15, .orient 4 11 12, .orient 4 11 13, .orient 4 11 14, .orient 4 11 15, .orient 4 12 13, .orient 4 12 14,
  .orient 4 12 15, .orient 4 13 14, .orient 4 13 15, .orient 4 14 15, .orient 5 6 7, .orient 5 6 8, .orient 5 6 9, .orient 5 6 10,
  .orient 5 6 11, .orient 5 6 12, .orient 5 6 13, .orient 5 6 14, .orient 5 6 15, .orient 5 7 8, .orient 5 7 9, .orient 5 7 10,
  .orient 5 7 11, .orient 5 7 12, .orient 5 7 13, .orient 5 7 14, .orient 5 7 15, .orient 5 8 9, .orient 5 8 10, .orient 5 8 11,
  .orient 5 8 12, .orient 5 8 13, .orient 5 8 14, .orient 5 8 15, .orient 5 9 10, .orient 5 9 11, .orient 5 9 12, .orient 5 9 13,
  .orient 5 9 14, .orient 5 9 15, .orient 5 10 11, .orient 5 10 12, .orient 5 10 13, .orient 5 10 14, .orient 5 10 15, .orient 5 11 12,
  .orient 5 11 13, .orient 5 11 14, .orient 5 11 15, .orient 5 12 13, .orient 5 12 14, .orient 5 12 15, .orient 5 13 14, .orient 5 13 15,
  .orient 5 14 15, .orient 6 7 8, .orient 6 7 9, .orient 6 7 10, .orient 6 7 11, .orient 6 7 12, .orient 6 7 13, .orient 6 7 14,
  .orient 6 7 15, .orient 6 8 9, .orient 6 8 10, .orient 6 8 11, .orient 6 8 12, .orient 6 8 13, .orient 6 8 14, .orient 6 8 15,
  .orient 6 9 10, .orient 6 9 11, .orient 6 9 12, .orient 6 9 13, .orient 6 9 14, .orient 6 9 15, .orient 6 10 11, .orient 6 10 12,
  .orient 6 10 13, .orient 6 10 14, .orient 6 10 15, .orient 6 11 12, .orient 6 11 13, .orient 6 11 14, .orient 6 11 15, .orient 6 12 13,
  .orient 6 12 14, .orient 6 12 15, .orient 6 13 14, .orient 6 13 15, .orient 6 14 15, .orient 7 8 9, .orient 7 8 10, .orient 7 8 11,
  .orient 7 8 12, .orient 7 8 13, .orient 7 8 14, .orient 7 8 15, .orient 7 9 10, .orient 7 9 11, .orient 7 9 12, .orient 7 9 13,
  .orient 7 9 14, .orient 7 9 15, .orient 7 10 11, .orient 7 10 12, .orient 7 10 13, .orient 7 10 14, .orient 7 10 15, .orient 7 11 12,
  .orient 7 11 13, .orient 7 11 14, .orient 7 11 15, .orient 7 12 13, .orient 7 12 14, .orient 7 12 15, .orient 7 13 14, .orient 7 13 15,
  .orient 7 14 15, .orient 8 9 10, .orient 8 9 11, .orient 8 9 12, .orient 8 9 13, .orient 8 9 14, .orient 8 9 15, .orient 8 10 11,
  .orient 8 10 12, .orient 8 10 13, .orient 8 10 14, .orient 8 10 15, .orient 8 11 12, .orient 8 11 13, .orient 8 11 14, .orient 8 11 15,
  .orient 8 12 13, .orient 8 12 14, .orient 8 12 15, .orient 8 13 14, .orient 8 13 15, .orient 8 14 15, .orient 9 10 11, .orient 9 10 12,
  .orient 9 10 13, .orient 9 10 14, .orient 9 10 15, .orient 9 11 12, .orient 9 11 13, .orient 9 11 14, .orient 9 11 15, .orient 9 12 13,
  .orient 9 12 14, .orient 9 12 15, .orient 9 13 14, .orient 9 13 15, .orient 9 14 15, .orient 10 11 12, .orient 10 11 13, .orient 10 11 14,
  .orient 10 11 15, .orient 10 12 13, .orient 10 12 14, .orient 10 12 15, .orient 10 13 14, .orient 10 13 15, .orient 10 14 15, .orient 11 12 13,
  .orient 11 12 14, .orient 11 12 15, .orient 11 13 14, .orient 11 13 15, .orient 11 14 15, .orient 12 13 14, .orient 12 13 15, .orient 12 14 15,
  .orient 13 14 15, .upper 0 2 3, .lower 0 2 3, .upper 0 2 4, .lower 0 2 4, .upper 0 2 5, .lower 0 2 5, .upper 0 2 6,
  .lower 0 2 6, .upper 0 2 7, .lower 0 2 7, .upper 0 2 8, .lower 0 2 8, .upper 0 2 9, .lower 0 2 9, .upper 0 2 10,
  .lower 0 2 10, .upper 0 2 11, .lower 0 2 11, .upper 0 2 12, .lower 0 2 12, .upper 0 2 13, .lower 0 2 13, .upper 0 2 14,
  .lower 0 2 14, .upper 0 2 15, .lower 0 2 15, .upper 0 3 4, .lower 0 3 4, .upper 0 3 5, .lower 0 3 5, .upper 0 3 6,
  .lower 0 3 6, .upper 0 3 7, .lower 0 3 7, .upper 0 3 8, .lower 0 3 8, .upper 0 3 9, .lower 0 3 9, .upper 0 3 10,
  .lower 0 3 10, .upper 0 3 11, .lower 0 3 11, .upper 0 3 12, .lower 0 3 12, .upper 0 3 13, .lower 0 3 13, .upper 0 3 14,
  .lower 0 3 14, .upper 0 3 15, .lower 0 3 15, .upper 0 4 5, .lower 0 4 5, .upper 0 4 6, .lower 0 4 6, .upper 0 4 7,
  .lower 0 4 7, .upper 0 4 8, .lower 0 4 8, .upper 0 4 9, .lower 0 4 9, .upper 0 4 10, .lower 0 4 10, .upper 0 4 11,
  .lower 0 4 11, .upper 0 4 12, .lower 0 4 12, .upper 0 4 13, .lower 0 4 13, .upper 0 4 14, .lower 0 4 14, .upper 0 4 15,
  .lower 0 4 15, .upper 0 5 6, .lower 0 5 6, .upper 0 5 7, .lower 0 5 7, .upper 0 5 8, .lower 0 5 8, .upper 0 5 9,
  .lower 0 5 9, .upper 0 5 10, .lower 0 5 10, .upper 0 5 11, .lower 0 5 11, .upper 0 5 12, .lower 0 5 12, .upper 0 5 13,
  .lower 0 5 13, .upper 0 5 14, .lower 0 5 14, .upper 0 5 15, .lower 0 5 15, .upper 0 6 7, .lower 0 6 7, .upper 0 6 8,
  .lower 0 6 8, .upper 0 6 9, .lower 0 6 9, .upper 0 6 10, .lower 0 6 10, .upper 0 6 11, .lower 0 6 11, .upper 0 6 12,
  .lower 0 6 12, .upper 0 6 13, .lower 0 6 13, .upper 0 6 14, .lower 0 6 14, .upper 0 6 15, .lower 0 6 15, .upper 0 7 8,
  .lower 0 7 8, .upper 0 7 9, .lower 0 7 9, .upper 0 7 10, .lower 0 7 10, .upper 0 7 11, .lower 0 7 11, .upper 0 7 12,
  .lower 0 7 12, .upper 0 7 13, .lower 0 7 13, .upper 0 7 14, .lower 0 7 14, .upper 0 7 15, .lower 0 7 15, .upper 0 8 9,
  .lower 0 8 9, .upper 0 8 10, .lower 0 8 10, .upper 0 8 11, .lower 0 8 11, .upper 0 8 12, .lower 0 8 12, .upper 0 8 13,
  .lower 0 8 13, .upper 0 8 14, .lower 0 8 14, .upper 0 8 15, .lower 0 8 15, .upper 0 9 10, .lower 0 9 10, .upper 0 9 11,
  .lower 0 9 11, .upper 0 9 12, .lower 0 9 12, .upper 0 9 13, .lower 0 9 13, .upper 0 9 14, .lower 0 9 14, .upper 0 9 15,
  .lower 0 9 15, .upper 0 10 11, .lower 0 10 11, .upper 0 10 12, .lower 0 10 12, .upper 0 10 13, .lower 0 10 13, .upper 0 10 14,
  .lower 0 10 14, .upper 0 10 15, .lower 0 10 15, .upper 0 11 12, .lower 0 11 12, .upper 0 11 13, .lower 0 11 13, .upper 0 11 14,
  .lower 0 11 14, .upper 0 11 15, .lower 0 11 15, .upper 0 12 13, .lower 0 12 13, .upper 0 12 14, .lower 0 12 14, .upper 0 12 15,
  .lower 0 12 15, .upper 0 13 14, .lower 0 13 14, .upper 0 13 15, .lower 0 13 15, .upper 0 14 15, .lower 0 14 15, .upper 1 3 4,
  .lower 1 3 4, .upper 1 3 5, .lower 1 3 5, .upper 1 3 6, .lower 1 3 6, .upper 1 3 7, .lower 1 3 7, .upper 1 3 8,
  .lower 1 3 8, .upper 1 3 9, .lower 1 3 9, .upper 1 3 10, .lower 1 3 10, .upper 1 3 11, .lower 1 3 11, .upper 1 3 12,
  .lower 1 3 12, .upper 1 3 13, .lower 1 3 13, .upper 1 3 14, .lower 1 3 14, .upper 1 3 15, .lower 1 3 15, .upper 1 4 5,
  .lower 1 4 5, .upper 1 4 6, .lower 1 4 6, .upper 1 4 7, .lower 1 4 7, .upper 1 4 8, .lower 1 4 8, .upper 1 4 9,
  .lower 1 4 9, .upper 1 4 10, .lower 1 4 10, .upper 1 4 11, .lower 1 4 11, .upper 1 4 12, .lower 1 4 12, .upper 1 4 13,
  .lower 1 4 13, .upper 1 4 14, .lower 1 4 14, .upper 1 4 15, .lower 1 4 15, .upper 1 5 6, .lower 1 5 6, .upper 1 5 7,
  .lower 1 5 7, .upper 1 5 8, .lower 1 5 8, .upper 1 5 9, .lower 1 5 9, .upper 1 5 10, .lower 1 5 10, .upper 1 5 11,
  .lower 1 5 11, .upper 1 5 12, .lower 1 5 12, .upper 1 5 13, .lower 1 5 13, .upper 1 5 14, .lower 1 5 14, .upper 1 5 15,
  .lower 1 5 15, .upper 1 6 7, .lower 1 6 7, .upper 1 6 8, .lower 1 6 8, .upper 1 6 9, .lower 1 6 9, .upper 1 6 10,
  .lower 1 6 10, .upper 1 6 11, .lower 1 6 11, .upper 1 6 12, .lower 1 6 12, .upper 1 6 13, .lower 1 6 13, .upper 1 6 14,
  .lower 1 6 14, .upper 1 6 15, .lower 1 6 15, .upper 1 7 8, .lower 1 7 8, .upper 1 7 9, .lower 1 7 9, .upper 1 7 10,
  .lower 1 7 10, .upper 1 7 11, .lower 1 7 11, .upper 1 7 12, .lower 1 7 12, .upper 1 7 13, .lower 1 7 13, .upper 1 7 14,
  .lower 1 7 14, .upper 1 7 15, .lower 1 7 15, .upper 1 8 9, .lower 1 8 9, .upper 1 8 10, .lower 1 8 10, .upper 1 8 11,
  .lower 1 8 11, .upper 1 8 12, .lower 1 8 12, .upper 1 8 13, .lower 1 8 13, .upper 1 8 14, .lower 1 8 14, .upper 1 8 15,
  .lower 1 8 15, .upper 1 9 10, .lower 1 9 10, .upper 1 9 11, .lower 1 9 11, .upper 1 9 12, .lower 1 9 12, .upper 1 9 13,
  .lower 1 9 13, .upper 1 9 14, .lower 1 9 14, .upper 1 9 15, .lower 1 9 15, .upper 1 10 11, .lower 1 10 11, .upper 1 10 12,
  .lower 1 10 12, .upper 1 10 13, .lower 1 10 13, .upper 1 10 14, .lower 1 10 14, .upper 1 10 15, .lower 1 10 15, .upper 1 11 12,
  .lower 1 11 12, .upper 1 11 13, .lower 1 11 13, .upper 1 11 14, .lower 1 11 14, .upper 1 11 15, .lower 1 11 15, .upper 1 12 13,
  .lower 1 12 13, .upper 1 12 14, .lower 1 12 14, .upper 1 12 15, .lower 1 12 15, .upper 1 13 14, .lower 1 13 14, .upper 1 13 15,
  .lower 1 13 15, .upper 1 14 15, .lower 1 14 15, .upper 2 4 5, .lower 2 4 5, .upper 2 4 6, .lower 2 4 6, .upper 2 4 7,
  .lower 2 4 7, .upper 2 4 8, .lower 2 4 8, .upper 2 4 9, .lower 2 4 9, .upper 2 4 10, .lower 2 4 10, .upper 2 4 11,
  .lower 2 4 11, .upper 2 4 12, .lower 2 4 12, .upper 2 4 13, .lower 2 4 13, .upper 2 4 14, .lower 2 4 14, .upper 2 4 15,
  .lower 2 4 15, .upper 2 5 6, .lower 2 5 6, .upper 2 5 7, .lower 2 5 7, .upper 2 5 8, .lower 2 5 8, .upper 2 5 9,
  .lower 2 5 9, .upper 2 5 10, .lower 2 5 10, .upper 2 5 11, .lower 2 5 11, .upper 2 5 12, .lower 2 5 12, .upper 2 5 13,
  .lower 2 5 13, .upper 2 5 14, .lower 2 5 14, .upper 2 5 15, .lower 2 5 15, .upper 2 6 7, .lower 2 6 7, .upper 2 6 8,
  .lower 2 6 8, .upper 2 6 9, .lower 2 6 9, .upper 2 6 10, .lower 2 6 10, .upper 2 6 11, .lower 2 6 11, .upper 2 6 12,
  .lower 2 6 12, .upper 2 6 13, .lower 2 6 13, .upper 2 6 14, .lower 2 6 14, .upper 2 6 15, .lower 2 6 15, .upper 2 7 8,
  .lower 2 7 8, .upper 2 7 9, .lower 2 7 9, .upper 2 7 10, .lower 2 7 10, .upper 2 7 11, .lower 2 7 11, .upper 2 7 12,
  .lower 2 7 12, .upper 2 7 13, .lower 2 7 13, .upper 2 7 14, .lower 2 7 14, .upper 2 7 15, .lower 2 7 15, .upper 2 8 9,
  .lower 2 8 9, .upper 2 8 10, .lower 2 8 10, .upper 2 8 11, .lower 2 8 11, .upper 2 8 12, .lower 2 8 12, .upper 2 8 13,
  .lower 2 8 13, .upper 2 8 14, .lower 2 8 14, .upper 2 8 15, .lower 2 8 15, .upper 2 9 10, .lower 2 9 10, .upper 2 9 11,
  .lower 2 9 11, .upper 2 9 12, .lower 2 9 12, .upper 2 9 13, .lower 2 9 13, .upper 2 9 14, .lower 2 9 14, .upper 2 9 15,
  .lower 2 9 15, .upper 2 10 11, .lower 2 10 11, .upper 2 10 12, .lower 2 10 12, .upper 2 10 13, .lower 2 10 13, .upper 2 10 14,
  .lower 2 10 14, .upper 2 10 15, .lower 2 10 15, .upper 2 11 12, .lower 2 11 12, .upper 2 11 13, .lower 2 11 13, .upper 2 11 14,
  .lower 2 11 14, .upper 2 11 15, .lower 2 11 15, .upper 2 12 13, .lower 2 12 13, .upper 2 12 14, .lower 2 12 14, .upper 2 12 15,
  .lower 2 12 15, .upper 2 13 14, .lower 2 13 14, .upper 2 13 15, .lower 2 13 15, .upper 2 14 15, .lower 2 14 15, .upper 3 5 6,
  .lower 3 5 6, .upper 3 5 7, .lower 3 5 7, .upper 3 5 8, .lower 3 5 8, .upper 3 5 9, .lower 3 5 9, .upper 3 5 10,
  .lower 3 5 10, .upper 3 5 11, .lower 3 5 11, .upper 3 5 12, .lower 3 5 12, .upper 3 5 13, .lower 3 5 13, .upper 3 5 14,
  .lower 3 5 14, .upper 3 5 15, .lower 3 5 15, .upper 3 6 7, .lower 3 6 7, .upper 3 6 8, .lower 3 6 8, .upper 3 6 9,
  .lower 3 6 9, .upper 3 6 10, .lower 3 6 10, .upper 3 6 11, .lower 3 6 11, .upper 3 6 12, .lower 3 6 12, .upper 3 6 13,
  .lower 3 6 13, .upper 3 6 14, .lower 3 6 14, .upper 3 6 15, .lower 3 6 15, .upper 3 7 8, .lower 3 7 8, .upper 3 7 9,
  .lower 3 7 9, .upper 3 7 10, .lower 3 7 10, .upper 3 7 11, .lower 3 7 11, .upper 3 7 12, .lower 3 7 12, .upper 3 7 13,
  .lower 3 7 13, .upper 3 7 14, .lower 3 7 14, .upper 3 7 15, .lower 3 7 15, .upper 3 8 9, .lower 3 8 9, .upper 3 8 10,
  .lower 3 8 10, .upper 3 8 11, .lower 3 8 11, .upper 3 8 12, .lower 3 8 12, .upper 3 8 13, .lower 3 8 13, .upper 3 8 14,
  .lower 3 8 14, .upper 3 8 15, .lower 3 8 15, .upper 3 9 10, .lower 3 9 10, .upper 3 9 11, .lower 3 9 11, .upper 3 9 12,
  .lower 3 9 12, .upper 3 9 13, .lower 3 9 13, .upper 3 9 14, .lower 3 9 14, .upper 3 9 15, .lower 3 9 15, .upper 3 10 11,
  .lower 3 10 11, .upper 3 10 12, .lower 3 10 12, .upper 3 10 13, .lower 3 10 13, .upper 3 10 14, .lower 3 10 14, .upper 3 10 15,
  .lower 3 10 15, .upper 3 11 12, .lower 3 11 12, .upper 3 11 13, .lower 3 11 13, .upper 3 11 14, .lower 3 11 14, .upper 3 11 15,
  .lower 3 11 15, .upper 3 12 13, .lower 3 12 13, .upper 3 12 14, .lower 3 12 14, .upper 3 12 15, .lower 3 12 15, .upper 3 13 14,
  .lower 3 13 14, .upper 3 13 15, .lower 3 13 15, .upper 3 14 15, .lower 3 14 15, .upper 4 6 7, .lower 4 6 7, .upper 4 6 8,
  .lower 4 6 8, .upper 4 6 9, .lower 4 6 9, .upper 4 6 10, .lower 4 6 10, .upper 4 6 11, .lower 4 6 11, .upper 4 6 12,
  .lower 4 6 12, .upper 4 6 13, .lower 4 6 13, .upper 4 6 14, .lower 4 6 14, .upper 4 6 15, .lower 4 6 15, .upper 4 7 8,
  .lower 4 7 8, .upper 4 7 9, .lower 4 7 9, .upper 4 7 10, .lower 4 7 10, .upper 4 7 11, .lower 4 7 11, .upper 4 7 12,
  .lower 4 7 12, .upper 4 7 13, .lower 4 7 13, .upper 4 7 14, .lower 4 7 14, .upper 4 7 15, .lower 4 7 15, .upper 4 8 9,
  .lower 4 8 9, .upper 4 8 10, .lower 4 8 10, .upper 4 8 11, .lower 4 8 11, .upper 4 8 12, .lower 4 8 12, .upper 4 8 13,
  .lower 4 8 13, .upper 4 8 14, .lower 4 8 14, .upper 4 8 15, .lower 4 8 15, .upper 4 9 10, .lower 4 9 10, .upper 4 9 11,
  .lower 4 9 11, .upper 4 9 12, .lower 4 9 12, .upper 4 9 13, .lower 4 9 13, .upper 4 9 14, .lower 4 9 14, .upper 4 9 15,
  .lower 4 9 15, .upper 4 10 11, .lower 4 10 11, .upper 4 10 12, .lower 4 10 12, .upper 4 10 13, .lower 4 10 13, .upper 4 10 14,
  .lower 4 10 14, .upper 4 10 15, .lower 4 10 15, .upper 4 11 12, .lower 4 11 12, .upper 4 11 13, .lower 4 11 13, .upper 4 11 14,
  .lower 4 11 14, .upper 4 11 15, .lower 4 11 15, .upper 4 12 13, .lower 4 12 13, .upper 4 12 14, .lower 4 12 14, .upper 4 12 15,
  .lower 4 12 15, .upper 4 13 14, .lower 4 13 14, .upper 4 13 15, .lower 4 13 15, .upper 4 14 15, .lower 4 14 15, .upper 5 7 8,
  .lower 5 7 8, .upper 5 7 9, .lower 5 7 9, .upper 5 7 10, .lower 5 7 10, .upper 5 7 11, .lower 5 7 11, .upper 5 7 12,
  .lower 5 7 12, .upper 5 7 13, .lower 5 7 13, .upper 5 7 14, .lower 5 7 14, .upper 5 7 15, .lower 5 7 15, .upper 5 8 9,
  .lower 5 8 9, .upper 5 8 10, .lower 5 8 10, .upper 5 8 11, .lower 5 8 11, .upper 5 8 12, .lower 5 8 12, .upper 5 8 13,
  .lower 5 8 13, .upper 5 8 14, .lower 5 8 14, .upper 5 8 15, .lower 5 8 15, .upper 5 9 10, .lower 5 9 10, .upper 5 9 11,
  .lower 5 9 11, .upper 5 9 12, .lower 5 9 12, .upper 5 9 13, .lower 5 9 13, .upper 5 9 14, .lower 5 9 14, .upper 5 9 15,
  .lower 5 9 15, .upper 5 10 11, .lower 5 10 11, .upper 5 10 12, .lower 5 10 12, .upper 5 10 13, .lower 5 10 13, .upper 5 10 14,
  .lower 5 10 14, .upper 5 10 15, .lower 5 10 15, .upper 5 11 12, .lower 5 11 12, .upper 5 11 13, .lower 5 11 13, .upper 5 11 14,
  .lower 5 11 14, .upper 5 11 15, .lower 5 11 15, .upper 5 12 13, .lower 5 12 13, .upper 5 12 14, .lower 5 12 14, .upper 5 12 15,
  .lower 5 12 15, .upper 5 13 14, .lower 5 13 14, .upper 5 13 15, .lower 5 13 15, .upper 5 14 15, .lower 5 14 15, .upper 6 8 9,
  .lower 6 8 9, .upper 6 8 10, .lower 6 8 10, .upper 6 8 11, .lower 6 8 11, .upper 6 8 12, .lower 6 8 12, .upper 6 8 13,
  .lower 6 8 13, .upper 6 8 14, .lower 6 8 14, .upper 6 8 15, .lower 6 8 15, .upper 6 9 10, .lower 6 9 10, .upper 6 9 11,
  .lower 6 9 11, .upper 6 9 12, .lower 6 9 12, .upper 6 9 13, .lower 6 9 13, .upper 6 9 14, .lower 6 9 14, .upper 6 9 15,
  .lower 6 9 15, .upper 6 10 11, .lower 6 10 11, .upper 6 10 12, .lower 6 10 12, .upper 6 10 13, .lower 6 10 13, .upper 6 10 14,
  .lower 6 10 14, .upper 6 10 15, .lower 6 10 15, .upper 6 11 12, .lower 6 11 12, .upper 6 11 13, .lower 6 11 13, .upper 6 11 14,
  .lower 6 11 14, .upper 6 11 15, .lower 6 11 15, .upper 6 12 13, .lower 6 12 13, .upper 6 12 14, .lower 6 12 14, .upper 6 12 15,
  .lower 6 12 15, .upper 6 13 14, .lower 6 13 14, .upper 6 13 15, .lower 6 13 15, .upper 6 14 15, .lower 6 14 15, .upper 7 9 10,
  .lower 7 9 10, .upper 7 9 11, .lower 7 9 11, .upper 7 9 12, .lower 7 9 12, .upper 7 9 13, .lower 7 9 13, .upper 7 9 14,
  .lower 7 9 14, .upper 7 9 15, .lower 7 9 15, .upper 7 10 11, .lower 7 10 11, .upper 7 10 12, .lower 7 10 12, .upper 7 10 13,
  .lower 7 10 13, .upper 7 10 14, .lower 7 10 14, .upper 7 10 15, .lower 7 10 15, .upper 7 11 12, .lower 7 11 12, .upper 7 11 13,
  .lower 7 11 13, .upper 7 11 14, .lower 7 11 14, .upper 7 11 15, .lower 7 11 15, .upper 7 12 13, .lower 7 12 13, .upper 7 12 14,
  .lower 7 12 14, .upper 7 12 15, .lower 7 12 15, .upper 7 13 14, .lower 7 13 14, .upper 7 13 15, .lower 7 13 15, .upper 7 14 15,
  .lower 7 14 15, .upper 8 10 11, .lower 8 10 11, .upper 8 10 12, .lower 8 10 12, .upper 8 10 13, .lower 8 10 13, .upper 8 10 14,
  .lower 8 10 14, .upper 8 10 15, .lower 8 10 15, .upper 8 11 12, .lower 8 11 12, .upper 8 11 13, .lower 8 11 13, .upper 8 11 14,
  .lower 8 11 14, .upper 8 11 15, .lower 8 11 15, .upper 8 12 13, .lower 8 12 13, .upper 8 12 14, .lower 8 12 14, .upper 8 12 15,
  .lower 8 12 15, .upper 8 13 14, .lower 8 13 14, .upper 8 13 15, .lower 8 13 15, .upper 8 14 15, .lower 8 14 15, .upper 9 11 12,
  .lower 9 11 12, .upper 9 11 13, .lower 9 11 13, .upper 9 11 14, .lower 9 11 14, .upper 9 11 15, .lower 9 11 15, .upper 9 12 13,
  .lower 9 12 13, .upper 9 12 14, .lower 9 12 14, .upper 9 12 15, .lower 9 12 15, .upper 9 13 14, .lower 9 13 14, .upper 9 13 15,
  .lower 9 13 15, .upper 9 14 15, .lower 9 14 15, .upper 10 12 13, .lower 10 12 13, .upper 10 12 14, .lower 10 12 14, .upper 10 12 15,
  .lower 10 12 15, .upper 10 13 14, .lower 10 13 14, .upper 10 13 15, .lower 10 13 15, .upper 10 14 15, .lower 10 14 15, .upper 11 13 14,
  .lower 11 13 14, .upper 11 13 15, .lower 11 13 15, .upper 11 14 15, .lower 11 14 15, .upper 12 14 15, .lower 12 14 15, .endpoint 0 3,
  .five 0 3 4, .five 0 3 5, .five 0 3 6, .five 0 3 7, .five 0 3 8, .five 0 3 9, .five 0 3 10, .five 0 3 11,
  .five 0 3 12, .five 0 3 13, .five 0 3 14, .five 0 3 15, .endpoint 0 4, .five 0 4 5, .five 0 4 6, .five 0 4 7,
  .five 0 4 8, .five 0 4 9, .five 0 4 10, .five 0 4 11, .five 0 4 12, .five 0 4 13, .five 0 4 14, .five 0 4 15,
  .endpoint 0 5, .five 0 5 6, .five 0 5 7, .five 0 5 8, .five 0 5 9, .five 0 5 10, .five 0 5 11, .five 0 5 12,
  .five 0 5 13, .five 0 5 14, .five 0 5 15, .endpoint 0 6, .five 0 6 7, .five 0 6 8, .five 0 6 9, .five 0 6 10,
  .five 0 6 11, .five 0 6 12, .five 0 6 13, .five 0 6 14, .five 0 6 15, .endpoint 0 7, .five 0 7 8, .five 0 7 9,
  .five 0 7 10, .five 0 7 11, .five 0 7 12, .five 0 7 13, .five 0 7 14, .five 0 7 15, .endpoint 0 8, .five 0 8 9,
  .five 0 8 10, .five 0 8 11, .five 0 8 12, .five 0 8 13, .five 0 8 14, .five 0 8 15, .endpoint 0 9, .five 0 9 10,
  .five 0 9 11, .five 0 9 12, .five 0 9 13, .five 0 9 14, .five 0 9 15, .endpoint 0 10, .five 0 10 11, .five 0 10 12,
  .five 0 10 13, .five 0 10 14, .five 0 10 15, .endpoint 0 11, .five 0 11 12, .five 0 11 13, .five 0 11 14, .five 0 11 15,
  .endpoint 0 12, .five 0 12 13, .five 0 12 14, .five 0 12 15, .endpoint 0 13, .five 0 13 14, .five 0 13 15, .endpoint 0 14,
  .five 0 14 15, .endpoint 0 15, .endpoint 1 4, .five 1 4 5, .five 1 4 6, .five 1 4 7, .five 1 4 8, .five 1 4 9,
  .five 1 4 10, .five 1 4 11, .five 1 4 12, .five 1 4 13, .five 1 4 14, .five 1 4 15, .endpoint 1 5, .five 1 5 6,
  .five 1 5 7, .five 1 5 8, .five 1 5 9, .five 1 5 10, .five 1 5 11, .five 1 5 12, .five 1 5 13, .five 1 5 14,
  .five 1 5 15, .endpoint 1 6, .five 1 6 7, .five 1 6 8, .five 1 6 9, .five 1 6 10, .five 1 6 11, .five 1 6 12,
  .five 1 6 13, .five 1 6 14, .five 1 6 15, .endpoint 1 7, .five 1 7 8, .five 1 7 9, .five 1 7 10, .five 1 7 11,
  .five 1 7 12, .five 1 7 13, .five 1 7 14, .five 1 7 15, .endpoint 1 8, .five 1 8 9, .five 1 8 10, .five 1 8 11,
  .five 1 8 12, .five 1 8 13, .five 1 8 14, .five 1 8 15, .endpoint 1 9, .five 1 9 10, .five 1 9 11, .five 1 9 12,
  .five 1 9 13, .five 1 9 14, .five 1 9 15, .endpoint 1 10, .five 1 10 11, .five 1 10 12, .five 1 10 13, .five 1 10 14,
  .five 1 10 15, .endpoint 1 11, .five 1 11 12, .five 1 11 13, .five 1 11 14, .five 1 11 15, .endpoint 1 12, .five 1 12 13,
  .five 1 12 14, .five 1 12 15, .endpoint 1 13, .five 1 13 14, .five 1 13 15, .endpoint 1 14, .five 1 14 15, .endpoint 1 15,
  .endpoint 2 5, .five 2 5 6, .five 2 5 7, .five 2 5 8, .five 2 5 9, .five 2 5 10, .five 2 5 11, .five 2 5 12,
  .five 2 5 13, .five 2 5 14, .five 2 5 15, .endpoint 2 6, .five 2 6 7, .five 2 6 8, .five 2 6 9, .five 2 6 10,
  .five 2 6 11, .five 2 6 12, .five 2 6 13, .five 2 6 14, .five 2 6 15, .endpoint 2 7, .five 2 7 8, .five 2 7 9,
  .five 2 7 10, .five 2 7 11, .five 2 7 12, .five 2 7 13, .five 2 7 14, .five 2 7 15, .endpoint 2 8, .five 2 8 9,
  .five 2 8 10, .five 2 8 11, .five 2 8 12, .five 2 8 13, .five 2 8 14, .five 2 8 15, .endpoint 2 9, .five 2 9 10,
  .five 2 9 11, .five 2 9 12, .five 2 9 13, .five 2 9 14, .five 2 9 15, .endpoint 2 10, .five 2 10 11, .five 2 10 12,
  .five 2 10 13, .five 2 10 14, .five 2 10 15, .endpoint 2 11, .five 2 11 12, .five 2 11 13, .five 2 11 14, .five 2 11 15,
  .endpoint 2 12, .five 2 12 13, .five 2 12 14, .five 2 12 15, .endpoint 2 13, .five 2 13 14, .five 2 13 15, .endpoint 2 14,
  .five 2 14 15, .endpoint 2 15, .endpoint 3 6, .five 3 6 7, .five 3 6 8, .five 3 6 9, .five 3 6 10, .five 3 6 11,
  .five 3 6 12, .five 3 6 13, .five 3 6 14, .five 3 6 15, .endpoint 3 7, .five 3 7 8, .five 3 7 9, .five 3 7 10,
  .five 3 7 11, .five 3 7 12, .five 3 7 13, .five 3 7 14, .five 3 7 15, .endpoint 3 8, .five 3 8 9, .five 3 8 10,
  .five 3 8 11, .five 3 8 12, .five 3 8 13, .five 3 8 14, .five 3 8 15, .endpoint 3 9, .five 3 9 10, .five 3 9 11,
  .five 3 9 12, .five 3 9 13, .five 3 9 14, .five 3 9 15, .endpoint 3 10, .five 3 10 11, .five 3 10 12, .five 3 10 13,
  .five 3 10 14, .five 3 10 15, .endpoint 3 11, .five 3 11 12, .five 3 11 13, .five 3 11 14, .five 3 11 15, .endpoint 3 12,
  .five 3 12 13, .five 3 12 14, .five 3 12 15, .endpoint 3 13, .five 3 13 14, .five 3 13 15, .endpoint 3 14, .five 3 14 15,
  .endpoint 3 15, .endpoint 4 7, .five 4 7 8, .five 4 7 9, .five 4 7 10, .five 4 7 11, .five 4 7 12, .five 4 7 13,
  .five 4 7 14, .five 4 7 15, .endpoint 4 8, .five 4 8 9, .five 4 8 10, .five 4 8 11, .five 4 8 12, .five 4 8 13,
  .five 4 8 14, .five 4 8 15, .endpoint 4 9, .five 4 9 10, .five 4 9 11, .five 4 9 12, .five 4 9 13, .five 4 9 14,
  .five 4 9 15, .endpoint 4 10, .five 4 10 11, .five 4 10 12, .five 4 10 13, .five 4 10 14, .five 4 10 15, .endpoint 4 11,
  .five 4 11 12, .five 4 11 13, .five 4 11 14, .five 4 11 15, .endpoint 4 12, .five 4 12 13, .five 4 12 14, .five 4 12 15,
  .endpoint 4 13, .five 4 13 14, .five 4 13 15, .endpoint 4 14, .five 4 14 15, .endpoint 4 15, .endpoint 5 8, .five 5 8 9,
  .five 5 8 10, .five 5 8 11, .five 5 8 12, .five 5 8 13, .five 5 8 14, .five 5 8 15, .endpoint 5 9, .five 5 9 10,
  .five 5 9 11, .five 5 9 12, .five 5 9 13, .five 5 9 14, .five 5 9 15, .endpoint 5 10, .five 5 10 11, .five 5 10 12,
  .five 5 10 13, .five 5 10 14, .five 5 10 15, .endpoint 5 11, .five 5 11 12, .five 5 11 13, .five 5 11 14, .five 5 11 15,
  .endpoint 5 12, .five 5 12 13, .five 5 12 14, .five 5 12 15, .endpoint 5 13, .five 5 13 14, .five 5 13 15, .endpoint 5 14,
  .five 5 14 15, .endpoint 5 15, .endpoint 6 9, .five 6 9 10, .five 6 9 11, .five 6 9 12, .five 6 9 13, .five 6 9 14,
  .five 6 9 15, .endpoint 6 10, .five 6 10 11, .five 6 10 12, .five 6 10 13, .five 6 10 14, .five 6 10 15, .endpoint 6 11,
  .five 6 11 12, .five 6 11 13, .five 6 11 14, .five 6 11 15, .endpoint 6 12, .five 6 12 13, .five 6 12 14, .five 6 12 15,
  .endpoint 6 13, .five 6 13 14, .five 6 13 15, .endpoint 6 14, .five 6 14 15, .endpoint 6 15, .endpoint 7 10, .five 7 10 11,
  .five 7 10 12, .five 7 10 13, .five 7 10 14, .five 7 10 15, .endpoint 7 11, .five 7 11 12, .five 7 11 13, .five 7 11 14,
  .five 7 11 15, .endpoint 7 12, .five 7 12 13, .five 7 12 14, .five 7 12 15, .endpoint 7 13, .five 7 13 14, .five 7 13 15,
  .endpoint 7 14, .five 7 14 15, .endpoint 7 15, .endpoint 8 11, .five 8 11 12, .five 8 11 13, .five 8 11 14, .five 8 11 15,
  .endpoint 8 12, .five 8 12 13, .five 8 12 14, .five 8 12 15, .endpoint 8 13, .five 8 13 14, .five 8 13 15, .endpoint 8 14,
  .five 8 14 15, .endpoint 8 15, .endpoint 9 12, .five 9 12 13, .five 9 12 14, .five 9 12 15, .endpoint 9 13, .five 9 13 14,
  .five 9 13 15, .endpoint 9 14, .five 9 14 15, .endpoint 9 15, .endpoint 10 13, .five 10 13 14, .five 10 13 15, .endpoint 10 14,
  .five 10 14 15, .endpoint 10 15, .endpoint 11 14, .five 11 14 15, .endpoint 11 15, .endpoint 12 15]

private abbrev tabRead (x : Atom) := entries[x.index]?

private def atomBlock0to15 : Segment Atom := Segment.leaf 15 [.unused, .orient 0 1 2, .orient 0 1 3, .orient 0 1 4, .orient 0 1 5, .orient 0 1 6, .orient 0 1 7, .orient 0 1 8, .orient 0 1 9, .orient 0 1 10, .orient 0 1 11, .orient 0 1 12, .orient 0 1 13, .orient 0 1 14, .orient 0 1 15] rfl
private def atomBlock15to30 : Segment Atom := Segment.leaf 15 [.orient 0 2 3, .orient 0 2 4, .orient 0 2 5, .orient 0 2 6, .orient 0 2 7, .orient 0 2 8, .orient 0 2 9, .orient 0 2 10, .orient 0 2 11, .orient 0 2 12, .orient 0 2 13, .orient 0 2 14, .orient 0 2 15, .orient 0 3 4, .orient 0 3 5] rfl
private def atomBlock0to30 : Segment Atom := Segment.join 30 atomBlock0to15 atomBlock15to30 rfl
private def atomBlock30to45 : Segment Atom := Segment.leaf 15 [.orient 0 3 6, .orient 0 3 7, .orient 0 3 8, .orient 0 3 9, .orient 0 3 10, .orient 0 3 11, .orient 0 3 12, .orient 0 3 13, .orient 0 3 14, .orient 0 3 15, .orient 0 4 5, .orient 0 4 6, .orient 0 4 7, .orient 0 4 8, .orient 0 4 9] rfl
private def atomBlock45to60 : Segment Atom := Segment.leaf 15 [.orient 0 4 10, .orient 0 4 11, .orient 0 4 12, .orient 0 4 13, .orient 0 4 14, .orient 0 4 15, .orient 0 5 6, .orient 0 5 7, .orient 0 5 8, .orient 0 5 9, .orient 0 5 10, .orient 0 5 11, .orient 0 5 12, .orient 0 5 13, .orient 0 5 14] rfl
private def atomBlock30to60 : Segment Atom := Segment.join 30 atomBlock30to45 atomBlock45to60 rfl
private def atomBlock0to60 : Segment Atom := Segment.join 60 atomBlock0to30 atomBlock30to60 rfl
private def atomBlock60to75 : Segment Atom := Segment.leaf 15 [.orient 0 5 15, .orient 0 6 7, .orient 0 6 8, .orient 0 6 9, .orient 0 6 10, .orient 0 6 11, .orient 0 6 12, .orient 0 6 13, .orient 0 6 14, .orient 0 6 15, .orient 0 7 8, .orient 0 7 9, .orient 0 7 10, .orient 0 7 11, .orient 0 7 12] rfl
private def atomBlock75to90 : Segment Atom := Segment.leaf 15 [.orient 0 7 13, .orient 0 7 14, .orient 0 7 15, .orient 0 8 9, .orient 0 8 10, .orient 0 8 11, .orient 0 8 12, .orient 0 8 13, .orient 0 8 14, .orient 0 8 15, .orient 0 9 10, .orient 0 9 11, .orient 0 9 12, .orient 0 9 13, .orient 0 9 14] rfl
private def atomBlock60to90 : Segment Atom := Segment.join 30 atomBlock60to75 atomBlock75to90 rfl
private def atomBlock90to105 : Segment Atom := Segment.leaf 15 [.orient 0 9 15, .orient 0 10 11, .orient 0 10 12, .orient 0 10 13, .orient 0 10 14, .orient 0 10 15, .orient 0 11 12, .orient 0 11 13, .orient 0 11 14, .orient 0 11 15, .orient 0 12 13, .orient 0 12 14, .orient 0 12 15, .orient 0 13 14, .orient 0 13 15] rfl
private def atomBlock105to120 : Segment Atom := Segment.leaf 15 [.orient 0 14 15, .orient 1 2 3, .orient 1 2 4, .orient 1 2 5, .orient 1 2 6, .orient 1 2 7, .orient 1 2 8, .orient 1 2 9, .orient 1 2 10, .orient 1 2 11, .orient 1 2 12, .orient 1 2 13, .orient 1 2 14, .orient 1 2 15, .orient 1 3 4] rfl
private def atomBlock90to120 : Segment Atom := Segment.join 30 atomBlock90to105 atomBlock105to120 rfl
private def atomBlock60to120 : Segment Atom := Segment.join 60 atomBlock60to90 atomBlock90to120 rfl
private def atomBlock0to120 : Segment Atom := Segment.join 120 atomBlock0to60 atomBlock60to120 rfl
private def atomBlock120to135 : Segment Atom := Segment.leaf 15 [.orient 1 3 5, .orient 1 3 6, .orient 1 3 7, .orient 1 3 8, .orient 1 3 9, .orient 1 3 10, .orient 1 3 11, .orient 1 3 12, .orient 1 3 13, .orient 1 3 14, .orient 1 3 15, .orient 1 4 5, .orient 1 4 6, .orient 1 4 7, .orient 1 4 8] rfl
private def atomBlock135to150 : Segment Atom := Segment.leaf 15 [.orient 1 4 9, .orient 1 4 10, .orient 1 4 11, .orient 1 4 12, .orient 1 4 13, .orient 1 4 14, .orient 1 4 15, .orient 1 5 6, .orient 1 5 7, .orient 1 5 8, .orient 1 5 9, .orient 1 5 10, .orient 1 5 11, .orient 1 5 12, .orient 1 5 13] rfl
private def atomBlock120to150 : Segment Atom := Segment.join 30 atomBlock120to135 atomBlock135to150 rfl
private def atomBlock150to165 : Segment Atom := Segment.leaf 15 [.orient 1 5 14, .orient 1 5 15, .orient 1 6 7, .orient 1 6 8, .orient 1 6 9, .orient 1 6 10, .orient 1 6 11, .orient 1 6 12, .orient 1 6 13, .orient 1 6 14, .orient 1 6 15, .orient 1 7 8, .orient 1 7 9, .orient 1 7 10, .orient 1 7 11] rfl
private def atomBlock165to180 : Segment Atom := Segment.leaf 15 [.orient 1 7 12, .orient 1 7 13, .orient 1 7 14, .orient 1 7 15, .orient 1 8 9, .orient 1 8 10, .orient 1 8 11, .orient 1 8 12, .orient 1 8 13, .orient 1 8 14, .orient 1 8 15, .orient 1 9 10, .orient 1 9 11, .orient 1 9 12, .orient 1 9 13] rfl
private def atomBlock150to180 : Segment Atom := Segment.join 30 atomBlock150to165 atomBlock165to180 rfl
private def atomBlock120to180 : Segment Atom := Segment.join 60 atomBlock120to150 atomBlock150to180 rfl
private def atomBlock180to195 : Segment Atom := Segment.leaf 15 [.orient 1 9 14, .orient 1 9 15, .orient 1 10 11, .orient 1 10 12, .orient 1 10 13, .orient 1 10 14, .orient 1 10 15, .orient 1 11 12, .orient 1 11 13, .orient 1 11 14, .orient 1 11 15, .orient 1 12 13, .orient 1 12 14, .orient 1 12 15, .orient 1 13 14] rfl
private def atomBlock195to210 : Segment Atom := Segment.leaf 15 [.orient 1 13 15, .orient 1 14 15, .orient 2 3 4, .orient 2 3 5, .orient 2 3 6, .orient 2 3 7, .orient 2 3 8, .orient 2 3 9, .orient 2 3 10, .orient 2 3 11, .orient 2 3 12, .orient 2 3 13, .orient 2 3 14, .orient 2 3 15, .orient 2 4 5] rfl
private def atomBlock180to210 : Segment Atom := Segment.join 30 atomBlock180to195 atomBlock195to210 rfl
private def atomBlock210to225 : Segment Atom := Segment.leaf 15 [.orient 2 4 6, .orient 2 4 7, .orient 2 4 8, .orient 2 4 9, .orient 2 4 10, .orient 2 4 11, .orient 2 4 12, .orient 2 4 13, .orient 2 4 14, .orient 2 4 15, .orient 2 5 6, .orient 2 5 7, .orient 2 5 8, .orient 2 5 9, .orient 2 5 10] rfl
private def atomBlock225to240 : Segment Atom := Segment.leaf 15 [.orient 2 5 11, .orient 2 5 12, .orient 2 5 13, .orient 2 5 14, .orient 2 5 15, .orient 2 6 7, .orient 2 6 8, .orient 2 6 9, .orient 2 6 10, .orient 2 6 11, .orient 2 6 12, .orient 2 6 13, .orient 2 6 14, .orient 2 6 15, .orient 2 7 8] rfl
private def atomBlock210to240 : Segment Atom := Segment.join 30 atomBlock210to225 atomBlock225to240 rfl
private def atomBlock180to240 : Segment Atom := Segment.join 60 atomBlock180to210 atomBlock210to240 rfl
private def atomBlock120to240 : Segment Atom := Segment.join 120 atomBlock120to180 atomBlock180to240 rfl
private def atomBlock0to240 : Segment Atom := Segment.join 240 atomBlock0to120 atomBlock120to240 rfl
private def atomBlock240to255 : Segment Atom := Segment.leaf 15 [.orient 2 7 9, .orient 2 7 10, .orient 2 7 11, .orient 2 7 12, .orient 2 7 13, .orient 2 7 14, .orient 2 7 15, .orient 2 8 9, .orient 2 8 10, .orient 2 8 11, .orient 2 8 12, .orient 2 8 13, .orient 2 8 14, .orient 2 8 15, .orient 2 9 10] rfl
private def atomBlock255to270 : Segment Atom := Segment.leaf 15 [.orient 2 9 11, .orient 2 9 12, .orient 2 9 13, .orient 2 9 14, .orient 2 9 15, .orient 2 10 11, .orient 2 10 12, .orient 2 10 13, .orient 2 10 14, .orient 2 10 15, .orient 2 11 12, .orient 2 11 13, .orient 2 11 14, .orient 2 11 15, .orient 2 12 13] rfl
private def atomBlock240to270 : Segment Atom := Segment.join 30 atomBlock240to255 atomBlock255to270 rfl
private def atomBlock270to285 : Segment Atom := Segment.leaf 15 [.orient 2 12 14, .orient 2 12 15, .orient 2 13 14, .orient 2 13 15, .orient 2 14 15, .orient 3 4 5, .orient 3 4 6, .orient 3 4 7, .orient 3 4 8, .orient 3 4 9, .orient 3 4 10, .orient 3 4 11, .orient 3 4 12, .orient 3 4 13, .orient 3 4 14] rfl
private def atomBlock285to300 : Segment Atom := Segment.leaf 15 [.orient 3 4 15, .orient 3 5 6, .orient 3 5 7, .orient 3 5 8, .orient 3 5 9, .orient 3 5 10, .orient 3 5 11, .orient 3 5 12, .orient 3 5 13, .orient 3 5 14, .orient 3 5 15, .orient 3 6 7, .orient 3 6 8, .orient 3 6 9, .orient 3 6 10] rfl
private def atomBlock270to300 : Segment Atom := Segment.join 30 atomBlock270to285 atomBlock285to300 rfl
private def atomBlock240to300 : Segment Atom := Segment.join 60 atomBlock240to270 atomBlock270to300 rfl
private def atomBlock300to315 : Segment Atom := Segment.leaf 15 [.orient 3 6 11, .orient 3 6 12, .orient 3 6 13, .orient 3 6 14, .orient 3 6 15, .orient 3 7 8, .orient 3 7 9, .orient 3 7 10, .orient 3 7 11, .orient 3 7 12, .orient 3 7 13, .orient 3 7 14, .orient 3 7 15, .orient 3 8 9, .orient 3 8 10] rfl
private def atomBlock315to330 : Segment Atom := Segment.leaf 15 [.orient 3 8 11, .orient 3 8 12, .orient 3 8 13, .orient 3 8 14, .orient 3 8 15, .orient 3 9 10, .orient 3 9 11, .orient 3 9 12, .orient 3 9 13, .orient 3 9 14, .orient 3 9 15, .orient 3 10 11, .orient 3 10 12, .orient 3 10 13, .orient 3 10 14] rfl
private def atomBlock300to330 : Segment Atom := Segment.join 30 atomBlock300to315 atomBlock315to330 rfl
private def atomBlock330to345 : Segment Atom := Segment.leaf 15 [.orient 3 10 15, .orient 3 11 12, .orient 3 11 13, .orient 3 11 14, .orient 3 11 15, .orient 3 12 13, .orient 3 12 14, .orient 3 12 15, .orient 3 13 14, .orient 3 13 15, .orient 3 14 15, .orient 4 5 6, .orient 4 5 7, .orient 4 5 8, .orient 4 5 9] rfl
private def atomBlock345to360 : Segment Atom := Segment.leaf 15 [.orient 4 5 10, .orient 4 5 11, .orient 4 5 12, .orient 4 5 13, .orient 4 5 14, .orient 4 5 15, .orient 4 6 7, .orient 4 6 8, .orient 4 6 9, .orient 4 6 10, .orient 4 6 11, .orient 4 6 12, .orient 4 6 13, .orient 4 6 14, .orient 4 6 15] rfl
private def atomBlock330to360 : Segment Atom := Segment.join 30 atomBlock330to345 atomBlock345to360 rfl
private def atomBlock300to360 : Segment Atom := Segment.join 60 atomBlock300to330 atomBlock330to360 rfl
private def atomBlock240to360 : Segment Atom := Segment.join 120 atomBlock240to300 atomBlock300to360 rfl
private def atomBlock360to375 : Segment Atom := Segment.leaf 15 [.orient 4 7 8, .orient 4 7 9, .orient 4 7 10, .orient 4 7 11, .orient 4 7 12, .orient 4 7 13, .orient 4 7 14, .orient 4 7 15, .orient 4 8 9, .orient 4 8 10, .orient 4 8 11, .orient 4 8 12, .orient 4 8 13, .orient 4 8 14, .orient 4 8 15] rfl
private def atomBlock375to390 : Segment Atom := Segment.leaf 15 [.orient 4 9 10, .orient 4 9 11, .orient 4 9 12, .orient 4 9 13, .orient 4 9 14, .orient 4 9 15, .orient 4 10 11, .orient 4 10 12, .orient 4 10 13, .orient 4 10 14, .orient 4 10 15, .orient 4 11 12, .orient 4 11 13, .orient 4 11 14, .orient 4 11 15] rfl
private def atomBlock360to390 : Segment Atom := Segment.join 30 atomBlock360to375 atomBlock375to390 rfl
private def atomBlock390to405 : Segment Atom := Segment.leaf 15 [.orient 4 12 13, .orient 4 12 14, .orient 4 12 15, .orient 4 13 14, .orient 4 13 15, .orient 4 14 15, .orient 5 6 7, .orient 5 6 8, .orient 5 6 9, .orient 5 6 10, .orient 5 6 11, .orient 5 6 12, .orient 5 6 13, .orient 5 6 14, .orient 5 6 15] rfl
private def atomBlock405to420 : Segment Atom := Segment.leaf 15 [.orient 5 7 8, .orient 5 7 9, .orient 5 7 10, .orient 5 7 11, .orient 5 7 12, .orient 5 7 13, .orient 5 7 14, .orient 5 7 15, .orient 5 8 9, .orient 5 8 10, .orient 5 8 11, .orient 5 8 12, .orient 5 8 13, .orient 5 8 14, .orient 5 8 15] rfl
private def atomBlock390to420 : Segment Atom := Segment.join 30 atomBlock390to405 atomBlock405to420 rfl
private def atomBlock360to420 : Segment Atom := Segment.join 60 atomBlock360to390 atomBlock390to420 rfl
private def atomBlock420to435 : Segment Atom := Segment.leaf 15 [.orient 5 9 10, .orient 5 9 11, .orient 5 9 12, .orient 5 9 13, .orient 5 9 14, .orient 5 9 15, .orient 5 10 11, .orient 5 10 12, .orient 5 10 13, .orient 5 10 14, .orient 5 10 15, .orient 5 11 12, .orient 5 11 13, .orient 5 11 14, .orient 5 11 15] rfl
private def atomBlock435to450 : Segment Atom := Segment.leaf 15 [.orient 5 12 13, .orient 5 12 14, .orient 5 12 15, .orient 5 13 14, .orient 5 13 15, .orient 5 14 15, .orient 6 7 8, .orient 6 7 9, .orient 6 7 10, .orient 6 7 11, .orient 6 7 12, .orient 6 7 13, .orient 6 7 14, .orient 6 7 15, .orient 6 8 9] rfl
private def atomBlock420to450 : Segment Atom := Segment.join 30 atomBlock420to435 atomBlock435to450 rfl
private def atomBlock450to465 : Segment Atom := Segment.leaf 15 [.orient 6 8 10, .orient 6 8 11, .orient 6 8 12, .orient 6 8 13, .orient 6 8 14, .orient 6 8 15, .orient 6 9 10, .orient 6 9 11, .orient 6 9 12, .orient 6 9 13, .orient 6 9 14, .orient 6 9 15, .orient 6 10 11, .orient 6 10 12, .orient 6 10 13] rfl
private def atomBlock465to481 : Segment Atom := Segment.leaf 16 [.orient 6 10 14, .orient 6 10 15, .orient 6 11 12, .orient 6 11 13, .orient 6 11 14, .orient 6 11 15, .orient 6 12 13, .orient 6 12 14, .orient 6 12 15, .orient 6 13 14, .orient 6 13 15, .orient 6 14 15, .orient 7 8 9, .orient 7 8 10, .orient 7 8 11, .orient 7 8 12] rfl
private def atomBlock450to481 : Segment Atom := Segment.join 31 atomBlock450to465 atomBlock465to481 rfl
private def atomBlock420to481 : Segment Atom := Segment.join 61 atomBlock420to450 atomBlock450to481 rfl
private def atomBlock360to481 : Segment Atom := Segment.join 121 atomBlock360to420 atomBlock420to481 rfl
private def atomBlock240to481 : Segment Atom := Segment.join 241 atomBlock240to360 atomBlock360to481 rfl
private def atomBlock0to481 : Segment Atom := Segment.join 481 atomBlock0to240 atomBlock240to481 rfl
private def atomBlock481to496 : Segment Atom := Segment.leaf 15 [.orient 7 8 13, .orient 7 8 14, .orient 7 8 15, .orient 7 9 10, .orient 7 9 11, .orient 7 9 12, .orient 7 9 13, .orient 7 9 14, .orient 7 9 15, .orient 7 10 11, .orient 7 10 12, .orient 7 10 13, .orient 7 10 14, .orient 7 10 15, .orient 7 11 12] rfl
private def atomBlock496to511 : Segment Atom := Segment.leaf 15 [.orient 7 11 13, .orient 7 11 14, .orient 7 11 15, .orient 7 12 13, .orient 7 12 14, .orient 7 12 15, .orient 7 13 14, .orient 7 13 15, .orient 7 14 15, .orient 8 9 10, .orient 8 9 11, .orient 8 9 12, .orient 8 9 13, .orient 8 9 14, .orient 8 9 15] rfl
private def atomBlock481to511 : Segment Atom := Segment.join 30 atomBlock481to496 atomBlock496to511 rfl
private def atomBlock511to526 : Segment Atom := Segment.leaf 15 [.orient 8 10 11, .orient 8 10 12, .orient 8 10 13, .orient 8 10 14, .orient 8 10 15, .orient 8 11 12, .orient 8 11 13, .orient 8 11 14, .orient 8 11 15, .orient 8 12 13, .orient 8 12 14, .orient 8 12 15, .orient 8 13 14, .orient 8 13 15, .orient 8 14 15] rfl
private def atomBlock526to541 : Segment Atom := Segment.leaf 15 [.orient 9 10 11, .orient 9 10 12, .orient 9 10 13, .orient 9 10 14, .orient 9 10 15, .orient 9 11 12, .orient 9 11 13, .orient 9 11 14, .orient 9 11 15, .orient 9 12 13, .orient 9 12 14, .orient 9 12 15, .orient 9 13 14, .orient 9 13 15, .orient 9 14 15] rfl
private def atomBlock511to541 : Segment Atom := Segment.join 30 atomBlock511to526 atomBlock526to541 rfl
private def atomBlock481to541 : Segment Atom := Segment.join 60 atomBlock481to511 atomBlock511to541 rfl
private def atomBlock541to556 : Segment Atom := Segment.leaf 15 [.orient 10 11 12, .orient 10 11 13, .orient 10 11 14, .orient 10 11 15, .orient 10 12 13, .orient 10 12 14, .orient 10 12 15, .orient 10 13 14, .orient 10 13 15, .orient 10 14 15, .orient 11 12 13, .orient 11 12 14, .orient 11 12 15, .orient 11 13 14, .orient 11 13 15] rfl
private def atomBlock556to571 : Segment Atom := Segment.leaf 15 [.orient 11 14 15, .orient 12 13 14, .orient 12 13 15, .orient 12 14 15, .orient 13 14 15, .upper 0 2 3, .lower 0 2 3, .upper 0 2 4, .lower 0 2 4, .upper 0 2 5, .lower 0 2 5, .upper 0 2 6, .lower 0 2 6, .upper 0 2 7, .lower 0 2 7] rfl
private def atomBlock541to571 : Segment Atom := Segment.join 30 atomBlock541to556 atomBlock556to571 rfl
private def atomBlock571to586 : Segment Atom := Segment.leaf 15 [.upper 0 2 8, .lower 0 2 8, .upper 0 2 9, .lower 0 2 9, .upper 0 2 10, .lower 0 2 10, .upper 0 2 11, .lower 0 2 11, .upper 0 2 12, .lower 0 2 12, .upper 0 2 13, .lower 0 2 13, .upper 0 2 14, .lower 0 2 14, .upper 0 2 15] rfl
private def atomBlock586to601 : Segment Atom := Segment.leaf 15 [.lower 0 2 15, .upper 0 3 4, .lower 0 3 4, .upper 0 3 5, .lower 0 3 5, .upper 0 3 6, .lower 0 3 6, .upper 0 3 7, .lower 0 3 7, .upper 0 3 8, .lower 0 3 8, .upper 0 3 9, .lower 0 3 9, .upper 0 3 10, .lower 0 3 10] rfl
private def atomBlock571to601 : Segment Atom := Segment.join 30 atomBlock571to586 atomBlock586to601 rfl
private def atomBlock541to601 : Segment Atom := Segment.join 60 atomBlock541to571 atomBlock571to601 rfl
private def atomBlock481to601 : Segment Atom := Segment.join 120 atomBlock481to541 atomBlock541to601 rfl
private def atomBlock601to616 : Segment Atom := Segment.leaf 15 [.upper 0 3 11, .lower 0 3 11, .upper 0 3 12, .lower 0 3 12, .upper 0 3 13, .lower 0 3 13, .upper 0 3 14, .lower 0 3 14, .upper 0 3 15, .lower 0 3 15, .upper 0 4 5, .lower 0 4 5, .upper 0 4 6, .lower 0 4 6, .upper 0 4 7] rfl
private def atomBlock616to631 : Segment Atom := Segment.leaf 15 [.lower 0 4 7, .upper 0 4 8, .lower 0 4 8, .upper 0 4 9, .lower 0 4 9, .upper 0 4 10, .lower 0 4 10, .upper 0 4 11, .lower 0 4 11, .upper 0 4 12, .lower 0 4 12, .upper 0 4 13, .lower 0 4 13, .upper 0 4 14, .lower 0 4 14] rfl
private def atomBlock601to631 : Segment Atom := Segment.join 30 atomBlock601to616 atomBlock616to631 rfl
private def atomBlock631to646 : Segment Atom := Segment.leaf 15 [.upper 0 4 15, .lower 0 4 15, .upper 0 5 6, .lower 0 5 6, .upper 0 5 7, .lower 0 5 7, .upper 0 5 8, .lower 0 5 8, .upper 0 5 9, .lower 0 5 9, .upper 0 5 10, .lower 0 5 10, .upper 0 5 11, .lower 0 5 11, .upper 0 5 12] rfl
private def atomBlock646to661 : Segment Atom := Segment.leaf 15 [.lower 0 5 12, .upper 0 5 13, .lower 0 5 13, .upper 0 5 14, .lower 0 5 14, .upper 0 5 15, .lower 0 5 15, .upper 0 6 7, .lower 0 6 7, .upper 0 6 8, .lower 0 6 8, .upper 0 6 9, .lower 0 6 9, .upper 0 6 10, .lower 0 6 10] rfl
private def atomBlock631to661 : Segment Atom := Segment.join 30 atomBlock631to646 atomBlock646to661 rfl
private def atomBlock601to661 : Segment Atom := Segment.join 60 atomBlock601to631 atomBlock631to661 rfl
private def atomBlock661to676 : Segment Atom := Segment.leaf 15 [.upper 0 6 11, .lower 0 6 11, .upper 0 6 12, .lower 0 6 12, .upper 0 6 13, .lower 0 6 13, .upper 0 6 14, .lower 0 6 14, .upper 0 6 15, .lower 0 6 15, .upper 0 7 8, .lower 0 7 8, .upper 0 7 9, .lower 0 7 9, .upper 0 7 10] rfl
private def atomBlock676to691 : Segment Atom := Segment.leaf 15 [.lower 0 7 10, .upper 0 7 11, .lower 0 7 11, .upper 0 7 12, .lower 0 7 12, .upper 0 7 13, .lower 0 7 13, .upper 0 7 14, .lower 0 7 14, .upper 0 7 15, .lower 0 7 15, .upper 0 8 9, .lower 0 8 9, .upper 0 8 10, .lower 0 8 10] rfl
private def atomBlock661to691 : Segment Atom := Segment.join 30 atomBlock661to676 atomBlock676to691 rfl
private def atomBlock691to706 : Segment Atom := Segment.leaf 15 [.upper 0 8 11, .lower 0 8 11, .upper 0 8 12, .lower 0 8 12, .upper 0 8 13, .lower 0 8 13, .upper 0 8 14, .lower 0 8 14, .upper 0 8 15, .lower 0 8 15, .upper 0 9 10, .lower 0 9 10, .upper 0 9 11, .lower 0 9 11, .upper 0 9 12] rfl
private def atomBlock706to722 : Segment Atom := Segment.leaf 16 [.lower 0 9 12, .upper 0 9 13, .lower 0 9 13, .upper 0 9 14, .lower 0 9 14, .upper 0 9 15, .lower 0 9 15, .upper 0 10 11, .lower 0 10 11, .upper 0 10 12, .lower 0 10 12, .upper 0 10 13, .lower 0 10 13, .upper 0 10 14, .lower 0 10 14, .upper 0 10 15] rfl
private def atomBlock691to722 : Segment Atom := Segment.join 31 atomBlock691to706 atomBlock706to722 rfl
private def atomBlock661to722 : Segment Atom := Segment.join 61 atomBlock661to691 atomBlock691to722 rfl
private def atomBlock601to722 : Segment Atom := Segment.join 121 atomBlock601to661 atomBlock661to722 rfl
private def atomBlock481to722 : Segment Atom := Segment.join 241 atomBlock481to601 atomBlock601to722 rfl
private def atomBlock722to737 : Segment Atom := Segment.leaf 15 [.lower 0 10 15, .upper 0 11 12, .lower 0 11 12, .upper 0 11 13, .lower 0 11 13, .upper 0 11 14, .lower 0 11 14, .upper 0 11 15, .lower 0 11 15, .upper 0 12 13, .lower 0 12 13, .upper 0 12 14, .lower 0 12 14, .upper 0 12 15, .lower 0 12 15] rfl
private def atomBlock737to752 : Segment Atom := Segment.leaf 15 [.upper 0 13 14, .lower 0 13 14, .upper 0 13 15, .lower 0 13 15, .upper 0 14 15, .lower 0 14 15, .upper 1 3 4, .lower 1 3 4, .upper 1 3 5, .lower 1 3 5, .upper 1 3 6, .lower 1 3 6, .upper 1 3 7, .lower 1 3 7, .upper 1 3 8] rfl
private def atomBlock722to752 : Segment Atom := Segment.join 30 atomBlock722to737 atomBlock737to752 rfl
private def atomBlock752to767 : Segment Atom := Segment.leaf 15 [.lower 1 3 8, .upper 1 3 9, .lower 1 3 9, .upper 1 3 10, .lower 1 3 10, .upper 1 3 11, .lower 1 3 11, .upper 1 3 12, .lower 1 3 12, .upper 1 3 13, .lower 1 3 13, .upper 1 3 14, .lower 1 3 14, .upper 1 3 15, .lower 1 3 15] rfl
private def atomBlock767to782 : Segment Atom := Segment.leaf 15 [.upper 1 4 5, .lower 1 4 5, .upper 1 4 6, .lower 1 4 6, .upper 1 4 7, .lower 1 4 7, .upper 1 4 8, .lower 1 4 8, .upper 1 4 9, .lower 1 4 9, .upper 1 4 10, .lower 1 4 10, .upper 1 4 11, .lower 1 4 11, .upper 1 4 12] rfl
private def atomBlock752to782 : Segment Atom := Segment.join 30 atomBlock752to767 atomBlock767to782 rfl
private def atomBlock722to782 : Segment Atom := Segment.join 60 atomBlock722to752 atomBlock752to782 rfl
private def atomBlock782to797 : Segment Atom := Segment.leaf 15 [.lower 1 4 12, .upper 1 4 13, .lower 1 4 13, .upper 1 4 14, .lower 1 4 14, .upper 1 4 15, .lower 1 4 15, .upper 1 5 6, .lower 1 5 6, .upper 1 5 7, .lower 1 5 7, .upper 1 5 8, .lower 1 5 8, .upper 1 5 9, .lower 1 5 9] rfl
private def atomBlock797to812 : Segment Atom := Segment.leaf 15 [.upper 1 5 10, .lower 1 5 10, .upper 1 5 11, .lower 1 5 11, .upper 1 5 12, .lower 1 5 12, .upper 1 5 13, .lower 1 5 13, .upper 1 5 14, .lower 1 5 14, .upper 1 5 15, .lower 1 5 15, .upper 1 6 7, .lower 1 6 7, .upper 1 6 8] rfl
private def atomBlock782to812 : Segment Atom := Segment.join 30 atomBlock782to797 atomBlock797to812 rfl
private def atomBlock812to827 : Segment Atom := Segment.leaf 15 [.lower 1 6 8, .upper 1 6 9, .lower 1 6 9, .upper 1 6 10, .lower 1 6 10, .upper 1 6 11, .lower 1 6 11, .upper 1 6 12, .lower 1 6 12, .upper 1 6 13, .lower 1 6 13, .upper 1 6 14, .lower 1 6 14, .upper 1 6 15, .lower 1 6 15] rfl
private def atomBlock827to842 : Segment Atom := Segment.leaf 15 [.upper 1 7 8, .lower 1 7 8, .upper 1 7 9, .lower 1 7 9, .upper 1 7 10, .lower 1 7 10, .upper 1 7 11, .lower 1 7 11, .upper 1 7 12, .lower 1 7 12, .upper 1 7 13, .lower 1 7 13, .upper 1 7 14, .lower 1 7 14, .upper 1 7 15] rfl
private def atomBlock812to842 : Segment Atom := Segment.join 30 atomBlock812to827 atomBlock827to842 rfl
private def atomBlock782to842 : Segment Atom := Segment.join 60 atomBlock782to812 atomBlock812to842 rfl
private def atomBlock722to842 : Segment Atom := Segment.join 120 atomBlock722to782 atomBlock782to842 rfl
private def atomBlock842to857 : Segment Atom := Segment.leaf 15 [.lower 1 7 15, .upper 1 8 9, .lower 1 8 9, .upper 1 8 10, .lower 1 8 10, .upper 1 8 11, .lower 1 8 11, .upper 1 8 12, .lower 1 8 12, .upper 1 8 13, .lower 1 8 13, .upper 1 8 14, .lower 1 8 14, .upper 1 8 15, .lower 1 8 15] rfl
private def atomBlock857to872 : Segment Atom := Segment.leaf 15 [.upper 1 9 10, .lower 1 9 10, .upper 1 9 11, .lower 1 9 11, .upper 1 9 12, .lower 1 9 12, .upper 1 9 13, .lower 1 9 13, .upper 1 9 14, .lower 1 9 14, .upper 1 9 15, .lower 1 9 15, .upper 1 10 11, .lower 1 10 11, .upper 1 10 12] rfl
private def atomBlock842to872 : Segment Atom := Segment.join 30 atomBlock842to857 atomBlock857to872 rfl
private def atomBlock872to887 : Segment Atom := Segment.leaf 15 [.lower 1 10 12, .upper 1 10 13, .lower 1 10 13, .upper 1 10 14, .lower 1 10 14, .upper 1 10 15, .lower 1 10 15, .upper 1 11 12, .lower 1 11 12, .upper 1 11 13, .lower 1 11 13, .upper 1 11 14, .lower 1 11 14, .upper 1 11 15, .lower 1 11 15] rfl
private def atomBlock887to902 : Segment Atom := Segment.leaf 15 [.upper 1 12 13, .lower 1 12 13, .upper 1 12 14, .lower 1 12 14, .upper 1 12 15, .lower 1 12 15, .upper 1 13 14, .lower 1 13 14, .upper 1 13 15, .lower 1 13 15, .upper 1 14 15, .lower 1 14 15, .upper 2 4 5, .lower 2 4 5, .upper 2 4 6] rfl
private def atomBlock872to902 : Segment Atom := Segment.join 30 atomBlock872to887 atomBlock887to902 rfl
private def atomBlock842to902 : Segment Atom := Segment.join 60 atomBlock842to872 atomBlock872to902 rfl
private def atomBlock902to917 : Segment Atom := Segment.leaf 15 [.lower 2 4 6, .upper 2 4 7, .lower 2 4 7, .upper 2 4 8, .lower 2 4 8, .upper 2 4 9, .lower 2 4 9, .upper 2 4 10, .lower 2 4 10, .upper 2 4 11, .lower 2 4 11, .upper 2 4 12, .lower 2 4 12, .upper 2 4 13, .lower 2 4 13] rfl
private def atomBlock917to932 : Segment Atom := Segment.leaf 15 [.upper 2 4 14, .lower 2 4 14, .upper 2 4 15, .lower 2 4 15, .upper 2 5 6, .lower 2 5 6, .upper 2 5 7, .lower 2 5 7, .upper 2 5 8, .lower 2 5 8, .upper 2 5 9, .lower 2 5 9, .upper 2 5 10, .lower 2 5 10, .upper 2 5 11] rfl
private def atomBlock902to932 : Segment Atom := Segment.join 30 atomBlock902to917 atomBlock917to932 rfl
private def atomBlock932to947 : Segment Atom := Segment.leaf 15 [.lower 2 5 11, .upper 2 5 12, .lower 2 5 12, .upper 2 5 13, .lower 2 5 13, .upper 2 5 14, .lower 2 5 14, .upper 2 5 15, .lower 2 5 15, .upper 2 6 7, .lower 2 6 7, .upper 2 6 8, .lower 2 6 8, .upper 2 6 9, .lower 2 6 9] rfl
private def atomBlock947to963 : Segment Atom := Segment.leaf 16 [.upper 2 6 10, .lower 2 6 10, .upper 2 6 11, .lower 2 6 11, .upper 2 6 12, .lower 2 6 12, .upper 2 6 13, .lower 2 6 13, .upper 2 6 14, .lower 2 6 14, .upper 2 6 15, .lower 2 6 15, .upper 2 7 8, .lower 2 7 8, .upper 2 7 9, .lower 2 7 9] rfl
private def atomBlock932to963 : Segment Atom := Segment.join 31 atomBlock932to947 atomBlock947to963 rfl
private def atomBlock902to963 : Segment Atom := Segment.join 61 atomBlock902to932 atomBlock932to963 rfl
private def atomBlock842to963 : Segment Atom := Segment.join 121 atomBlock842to902 atomBlock902to963 rfl
private def atomBlock722to963 : Segment Atom := Segment.join 241 atomBlock722to842 atomBlock842to963 rfl
private def atomBlock481to963 : Segment Atom := Segment.join 482 atomBlock481to722 atomBlock722to963 rfl
private def atomBlock0to963 : Segment Atom := Segment.join 963 atomBlock0to481 atomBlock481to963 rfl
private def atomBlock963to978 : Segment Atom := Segment.leaf 15 [.upper 2 7 10, .lower 2 7 10, .upper 2 7 11, .lower 2 7 11, .upper 2 7 12, .lower 2 7 12, .upper 2 7 13, .lower 2 7 13, .upper 2 7 14, .lower 2 7 14, .upper 2 7 15, .lower 2 7 15, .upper 2 8 9, .lower 2 8 9, .upper 2 8 10] rfl
private def atomBlock978to993 : Segment Atom := Segment.leaf 15 [.lower 2 8 10, .upper 2 8 11, .lower 2 8 11, .upper 2 8 12, .lower 2 8 12, .upper 2 8 13, .lower 2 8 13, .upper 2 8 14, .lower 2 8 14, .upper 2 8 15, .lower 2 8 15, .upper 2 9 10, .lower 2 9 10, .upper 2 9 11, .lower 2 9 11] rfl
private def atomBlock963to993 : Segment Atom := Segment.join 30 atomBlock963to978 atomBlock978to993 rfl
private def atomBlock993to1008 : Segment Atom := Segment.leaf 15 [.upper 2 9 12, .lower 2 9 12, .upper 2 9 13, .lower 2 9 13, .upper 2 9 14, .lower 2 9 14, .upper 2 9 15, .lower 2 9 15, .upper 2 10 11, .lower 2 10 11, .upper 2 10 12, .lower 2 10 12, .upper 2 10 13, .lower 2 10 13, .upper 2 10 14] rfl
private def atomBlock1008to1023 : Segment Atom := Segment.leaf 15 [.lower 2 10 14, .upper 2 10 15, .lower 2 10 15, .upper 2 11 12, .lower 2 11 12, .upper 2 11 13, .lower 2 11 13, .upper 2 11 14, .lower 2 11 14, .upper 2 11 15, .lower 2 11 15, .upper 2 12 13, .lower 2 12 13, .upper 2 12 14, .lower 2 12 14] rfl
private def atomBlock993to1023 : Segment Atom := Segment.join 30 atomBlock993to1008 atomBlock1008to1023 rfl
private def atomBlock963to1023 : Segment Atom := Segment.join 60 atomBlock963to993 atomBlock993to1023 rfl
private def atomBlock1023to1038 : Segment Atom := Segment.leaf 15 [.upper 2 12 15, .lower 2 12 15, .upper 2 13 14, .lower 2 13 14, .upper 2 13 15, .lower 2 13 15, .upper 2 14 15, .lower 2 14 15, .upper 3 5 6, .lower 3 5 6, .upper 3 5 7, .lower 3 5 7, .upper 3 5 8, .lower 3 5 8, .upper 3 5 9] rfl
private def atomBlock1038to1053 : Segment Atom := Segment.leaf 15 [.lower 3 5 9, .upper 3 5 10, .lower 3 5 10, .upper 3 5 11, .lower 3 5 11, .upper 3 5 12, .lower 3 5 12, .upper 3 5 13, .lower 3 5 13, .upper 3 5 14, .lower 3 5 14, .upper 3 5 15, .lower 3 5 15, .upper 3 6 7, .lower 3 6 7] rfl
private def atomBlock1023to1053 : Segment Atom := Segment.join 30 atomBlock1023to1038 atomBlock1038to1053 rfl
private def atomBlock1053to1068 : Segment Atom := Segment.leaf 15 [.upper 3 6 8, .lower 3 6 8, .upper 3 6 9, .lower 3 6 9, .upper 3 6 10, .lower 3 6 10, .upper 3 6 11, .lower 3 6 11, .upper 3 6 12, .lower 3 6 12, .upper 3 6 13, .lower 3 6 13, .upper 3 6 14, .lower 3 6 14, .upper 3 6 15] rfl
private def atomBlock1068to1083 : Segment Atom := Segment.leaf 15 [.lower 3 6 15, .upper 3 7 8, .lower 3 7 8, .upper 3 7 9, .lower 3 7 9, .upper 3 7 10, .lower 3 7 10, .upper 3 7 11, .lower 3 7 11, .upper 3 7 12, .lower 3 7 12, .upper 3 7 13, .lower 3 7 13, .upper 3 7 14, .lower 3 7 14] rfl
private def atomBlock1053to1083 : Segment Atom := Segment.join 30 atomBlock1053to1068 atomBlock1068to1083 rfl
private def atomBlock1023to1083 : Segment Atom := Segment.join 60 atomBlock1023to1053 atomBlock1053to1083 rfl
private def atomBlock963to1083 : Segment Atom := Segment.join 120 atomBlock963to1023 atomBlock1023to1083 rfl
private def atomBlock1083to1098 : Segment Atom := Segment.leaf 15 [.upper 3 7 15, .lower 3 7 15, .upper 3 8 9, .lower 3 8 9, .upper 3 8 10, .lower 3 8 10, .upper 3 8 11, .lower 3 8 11, .upper 3 8 12, .lower 3 8 12, .upper 3 8 13, .lower 3 8 13, .upper 3 8 14, .lower 3 8 14, .upper 3 8 15] rfl
private def atomBlock1098to1113 : Segment Atom := Segment.leaf 15 [.lower 3 8 15, .upper 3 9 10, .lower 3 9 10, .upper 3 9 11, .lower 3 9 11, .upper 3 9 12, .lower 3 9 12, .upper 3 9 13, .lower 3 9 13, .upper 3 9 14, .lower 3 9 14, .upper 3 9 15, .lower 3 9 15, .upper 3 10 11, .lower 3 10 11] rfl
private def atomBlock1083to1113 : Segment Atom := Segment.join 30 atomBlock1083to1098 atomBlock1098to1113 rfl
private def atomBlock1113to1128 : Segment Atom := Segment.leaf 15 [.upper 3 10 12, .lower 3 10 12, .upper 3 10 13, .lower 3 10 13, .upper 3 10 14, .lower 3 10 14, .upper 3 10 15, .lower 3 10 15, .upper 3 11 12, .lower 3 11 12, .upper 3 11 13, .lower 3 11 13, .upper 3 11 14, .lower 3 11 14, .upper 3 11 15] rfl
private def atomBlock1128to1143 : Segment Atom := Segment.leaf 15 [.lower 3 11 15, .upper 3 12 13, .lower 3 12 13, .upper 3 12 14, .lower 3 12 14, .upper 3 12 15, .lower 3 12 15, .upper 3 13 14, .lower 3 13 14, .upper 3 13 15, .lower 3 13 15, .upper 3 14 15, .lower 3 14 15, .upper 4 6 7, .lower 4 6 7] rfl
private def atomBlock1113to1143 : Segment Atom := Segment.join 30 atomBlock1113to1128 atomBlock1128to1143 rfl
private def atomBlock1083to1143 : Segment Atom := Segment.join 60 atomBlock1083to1113 atomBlock1113to1143 rfl
private def atomBlock1143to1158 : Segment Atom := Segment.leaf 15 [.upper 4 6 8, .lower 4 6 8, .upper 4 6 9, .lower 4 6 9, .upper 4 6 10, .lower 4 6 10, .upper 4 6 11, .lower 4 6 11, .upper 4 6 12, .lower 4 6 12, .upper 4 6 13, .lower 4 6 13, .upper 4 6 14, .lower 4 6 14, .upper 4 6 15] rfl
private def atomBlock1158to1173 : Segment Atom := Segment.leaf 15 [.lower 4 6 15, .upper 4 7 8, .lower 4 7 8, .upper 4 7 9, .lower 4 7 9, .upper 4 7 10, .lower 4 7 10, .upper 4 7 11, .lower 4 7 11, .upper 4 7 12, .lower 4 7 12, .upper 4 7 13, .lower 4 7 13, .upper 4 7 14, .lower 4 7 14] rfl
private def atomBlock1143to1173 : Segment Atom := Segment.join 30 atomBlock1143to1158 atomBlock1158to1173 rfl
private def atomBlock1173to1188 : Segment Atom := Segment.leaf 15 [.upper 4 7 15, .lower 4 7 15, .upper 4 8 9, .lower 4 8 9, .upper 4 8 10, .lower 4 8 10, .upper 4 8 11, .lower 4 8 11, .upper 4 8 12, .lower 4 8 12, .upper 4 8 13, .lower 4 8 13, .upper 4 8 14, .lower 4 8 14, .upper 4 8 15] rfl
private def atomBlock1188to1203 : Segment Atom := Segment.leaf 15 [.lower 4 8 15, .upper 4 9 10, .lower 4 9 10, .upper 4 9 11, .lower 4 9 11, .upper 4 9 12, .lower 4 9 12, .upper 4 9 13, .lower 4 9 13, .upper 4 9 14, .lower 4 9 14, .upper 4 9 15, .lower 4 9 15, .upper 4 10 11, .lower 4 10 11] rfl
private def atomBlock1173to1203 : Segment Atom := Segment.join 30 atomBlock1173to1188 atomBlock1188to1203 rfl
private def atomBlock1143to1203 : Segment Atom := Segment.join 60 atomBlock1143to1173 atomBlock1173to1203 rfl
private def atomBlock1083to1203 : Segment Atom := Segment.join 120 atomBlock1083to1143 atomBlock1143to1203 rfl
private def atomBlock963to1203 : Segment Atom := Segment.join 240 atomBlock963to1083 atomBlock1083to1203 rfl
private def atomBlock1203to1218 : Segment Atom := Segment.leaf 15 [.upper 4 10 12, .lower 4 10 12, .upper 4 10 13, .lower 4 10 13, .upper 4 10 14, .lower 4 10 14, .upper 4 10 15, .lower 4 10 15, .upper 4 11 12, .lower 4 11 12, .upper 4 11 13, .lower 4 11 13, .upper 4 11 14, .lower 4 11 14, .upper 4 11 15] rfl
private def atomBlock1218to1233 : Segment Atom := Segment.leaf 15 [.lower 4 11 15, .upper 4 12 13, .lower 4 12 13, .upper 4 12 14, .lower 4 12 14, .upper 4 12 15, .lower 4 12 15, .upper 4 13 14, .lower 4 13 14, .upper 4 13 15, .lower 4 13 15, .upper 4 14 15, .lower 4 14 15, .upper 5 7 8, .lower 5 7 8] rfl
private def atomBlock1203to1233 : Segment Atom := Segment.join 30 atomBlock1203to1218 atomBlock1218to1233 rfl
private def atomBlock1233to1248 : Segment Atom := Segment.leaf 15 [.upper 5 7 9, .lower 5 7 9, .upper 5 7 10, .lower 5 7 10, .upper 5 7 11, .lower 5 7 11, .upper 5 7 12, .lower 5 7 12, .upper 5 7 13, .lower 5 7 13, .upper 5 7 14, .lower 5 7 14, .upper 5 7 15, .lower 5 7 15, .upper 5 8 9] rfl
private def atomBlock1248to1263 : Segment Atom := Segment.leaf 15 [.lower 5 8 9, .upper 5 8 10, .lower 5 8 10, .upper 5 8 11, .lower 5 8 11, .upper 5 8 12, .lower 5 8 12, .upper 5 8 13, .lower 5 8 13, .upper 5 8 14, .lower 5 8 14, .upper 5 8 15, .lower 5 8 15, .upper 5 9 10, .lower 5 9 10] rfl
private def atomBlock1233to1263 : Segment Atom := Segment.join 30 atomBlock1233to1248 atomBlock1248to1263 rfl
private def atomBlock1203to1263 : Segment Atom := Segment.join 60 atomBlock1203to1233 atomBlock1233to1263 rfl
private def atomBlock1263to1278 : Segment Atom := Segment.leaf 15 [.upper 5 9 11, .lower 5 9 11, .upper 5 9 12, .lower 5 9 12, .upper 5 9 13, .lower 5 9 13, .upper 5 9 14, .lower 5 9 14, .upper 5 9 15, .lower 5 9 15, .upper 5 10 11, .lower 5 10 11, .upper 5 10 12, .lower 5 10 12, .upper 5 10 13] rfl
private def atomBlock1278to1293 : Segment Atom := Segment.leaf 15 [.lower 5 10 13, .upper 5 10 14, .lower 5 10 14, .upper 5 10 15, .lower 5 10 15, .upper 5 11 12, .lower 5 11 12, .upper 5 11 13, .lower 5 11 13, .upper 5 11 14, .lower 5 11 14, .upper 5 11 15, .lower 5 11 15, .upper 5 12 13, .lower 5 12 13] rfl
private def atomBlock1263to1293 : Segment Atom := Segment.join 30 atomBlock1263to1278 atomBlock1278to1293 rfl
private def atomBlock1293to1308 : Segment Atom := Segment.leaf 15 [.upper 5 12 14, .lower 5 12 14, .upper 5 12 15, .lower 5 12 15, .upper 5 13 14, .lower 5 13 14, .upper 5 13 15, .lower 5 13 15, .upper 5 14 15, .lower 5 14 15, .upper 6 8 9, .lower 6 8 9, .upper 6 8 10, .lower 6 8 10, .upper 6 8 11] rfl
private def atomBlock1308to1323 : Segment Atom := Segment.leaf 15 [.lower 6 8 11, .upper 6 8 12, .lower 6 8 12, .upper 6 8 13, .lower 6 8 13, .upper 6 8 14, .lower 6 8 14, .upper 6 8 15, .lower 6 8 15, .upper 6 9 10, .lower 6 9 10, .upper 6 9 11, .lower 6 9 11, .upper 6 9 12, .lower 6 9 12] rfl
private def atomBlock1293to1323 : Segment Atom := Segment.join 30 atomBlock1293to1308 atomBlock1308to1323 rfl
private def atomBlock1263to1323 : Segment Atom := Segment.join 60 atomBlock1263to1293 atomBlock1293to1323 rfl
private def atomBlock1203to1323 : Segment Atom := Segment.join 120 atomBlock1203to1263 atomBlock1263to1323 rfl
private def atomBlock1323to1338 : Segment Atom := Segment.leaf 15 [.upper 6 9 13, .lower 6 9 13, .upper 6 9 14, .lower 6 9 14, .upper 6 9 15, .lower 6 9 15, .upper 6 10 11, .lower 6 10 11, .upper 6 10 12, .lower 6 10 12, .upper 6 10 13, .lower 6 10 13, .upper 6 10 14, .lower 6 10 14, .upper 6 10 15] rfl
private def atomBlock1338to1353 : Segment Atom := Segment.leaf 15 [.lower 6 10 15, .upper 6 11 12, .lower 6 11 12, .upper 6 11 13, .lower 6 11 13, .upper 6 11 14, .lower 6 11 14, .upper 6 11 15, .lower 6 11 15, .upper 6 12 13, .lower 6 12 13, .upper 6 12 14, .lower 6 12 14, .upper 6 12 15, .lower 6 12 15] rfl
private def atomBlock1323to1353 : Segment Atom := Segment.join 30 atomBlock1323to1338 atomBlock1338to1353 rfl
private def atomBlock1353to1368 : Segment Atom := Segment.leaf 15 [.upper 6 13 14, .lower 6 13 14, .upper 6 13 15, .lower 6 13 15, .upper 6 14 15, .lower 6 14 15, .upper 7 9 10, .lower 7 9 10, .upper 7 9 11, .lower 7 9 11, .upper 7 9 12, .lower 7 9 12, .upper 7 9 13, .lower 7 9 13, .upper 7 9 14] rfl
private def atomBlock1368to1383 : Segment Atom := Segment.leaf 15 [.lower 7 9 14, .upper 7 9 15, .lower 7 9 15, .upper 7 10 11, .lower 7 10 11, .upper 7 10 12, .lower 7 10 12, .upper 7 10 13, .lower 7 10 13, .upper 7 10 14, .lower 7 10 14, .upper 7 10 15, .lower 7 10 15, .upper 7 11 12, .lower 7 11 12] rfl
private def atomBlock1353to1383 : Segment Atom := Segment.join 30 atomBlock1353to1368 atomBlock1368to1383 rfl
private def atomBlock1323to1383 : Segment Atom := Segment.join 60 atomBlock1323to1353 atomBlock1353to1383 rfl
private def atomBlock1383to1398 : Segment Atom := Segment.leaf 15 [.upper 7 11 13, .lower 7 11 13, .upper 7 11 14, .lower 7 11 14, .upper 7 11 15, .lower 7 11 15, .upper 7 12 13, .lower 7 12 13, .upper 7 12 14, .lower 7 12 14, .upper 7 12 15, .lower 7 12 15, .upper 7 13 14, .lower 7 13 14, .upper 7 13 15] rfl
private def atomBlock1398to1413 : Segment Atom := Segment.leaf 15 [.lower 7 13 15, .upper 7 14 15, .lower 7 14 15, .upper 8 10 11, .lower 8 10 11, .upper 8 10 12, .lower 8 10 12, .upper 8 10 13, .lower 8 10 13, .upper 8 10 14, .lower 8 10 14, .upper 8 10 15, .lower 8 10 15, .upper 8 11 12, .lower 8 11 12] rfl
private def atomBlock1383to1413 : Segment Atom := Segment.join 30 atomBlock1383to1398 atomBlock1398to1413 rfl
private def atomBlock1413to1428 : Segment Atom := Segment.leaf 15 [.upper 8 11 13, .lower 8 11 13, .upper 8 11 14, .lower 8 11 14, .upper 8 11 15, .lower 8 11 15, .upper 8 12 13, .lower 8 12 13, .upper 8 12 14, .lower 8 12 14, .upper 8 12 15, .lower 8 12 15, .upper 8 13 14, .lower 8 13 14, .upper 8 13 15] rfl
private def atomBlock1428to1444 : Segment Atom := Segment.leaf 16 [.lower 8 13 15, .upper 8 14 15, .lower 8 14 15, .upper 9 11 12, .lower 9 11 12, .upper 9 11 13, .lower 9 11 13, .upper 9 11 14, .lower 9 11 14, .upper 9 11 15, .lower 9 11 15, .upper 9 12 13, .lower 9 12 13, .upper 9 12 14, .lower 9 12 14, .upper 9 12 15] rfl
private def atomBlock1413to1444 : Segment Atom := Segment.join 31 atomBlock1413to1428 atomBlock1428to1444 rfl
private def atomBlock1383to1444 : Segment Atom := Segment.join 61 atomBlock1383to1413 atomBlock1413to1444 rfl
private def atomBlock1323to1444 : Segment Atom := Segment.join 121 atomBlock1323to1383 atomBlock1383to1444 rfl
private def atomBlock1203to1444 : Segment Atom := Segment.join 241 atomBlock1203to1323 atomBlock1323to1444 rfl
private def atomBlock963to1444 : Segment Atom := Segment.join 481 atomBlock963to1203 atomBlock1203to1444 rfl
private def atomBlock1444to1459 : Segment Atom := Segment.leaf 15 [.lower 9 12 15, .upper 9 13 14, .lower 9 13 14, .upper 9 13 15, .lower 9 13 15, .upper 9 14 15, .lower 9 14 15, .upper 10 12 13, .lower 10 12 13, .upper 10 12 14, .lower 10 12 14, .upper 10 12 15, .lower 10 12 15, .upper 10 13 14, .lower 10 13 14] rfl
private def atomBlock1459to1474 : Segment Atom := Segment.leaf 15 [.upper 10 13 15, .lower 10 13 15, .upper 10 14 15, .lower 10 14 15, .upper 11 13 14, .lower 11 13 14, .upper 11 13 15, .lower 11 13 15, .upper 11 14 15, .lower 11 14 15, .upper 12 14 15, .lower 12 14 15, .endpoint 0 3, .five 0 3 4, .five 0 3 5] rfl
private def atomBlock1444to1474 : Segment Atom := Segment.join 30 atomBlock1444to1459 atomBlock1459to1474 rfl
private def atomBlock1474to1489 : Segment Atom := Segment.leaf 15 [.five 0 3 6, .five 0 3 7, .five 0 3 8, .five 0 3 9, .five 0 3 10, .five 0 3 11, .five 0 3 12, .five 0 3 13, .five 0 3 14, .five 0 3 15, .endpoint 0 4, .five 0 4 5, .five 0 4 6, .five 0 4 7, .five 0 4 8] rfl
private def atomBlock1489to1504 : Segment Atom := Segment.leaf 15 [.five 0 4 9, .five 0 4 10, .five 0 4 11, .five 0 4 12, .five 0 4 13, .five 0 4 14, .five 0 4 15, .endpoint 0 5, .five 0 5 6, .five 0 5 7, .five 0 5 8, .five 0 5 9, .five 0 5 10, .five 0 5 11, .five 0 5 12] rfl
private def atomBlock1474to1504 : Segment Atom := Segment.join 30 atomBlock1474to1489 atomBlock1489to1504 rfl
private def atomBlock1444to1504 : Segment Atom := Segment.join 60 atomBlock1444to1474 atomBlock1474to1504 rfl
private def atomBlock1504to1519 : Segment Atom := Segment.leaf 15 [.five 0 5 13, .five 0 5 14, .five 0 5 15, .endpoint 0 6, .five 0 6 7, .five 0 6 8, .five 0 6 9, .five 0 6 10, .five 0 6 11, .five 0 6 12, .five 0 6 13, .five 0 6 14, .five 0 6 15, .endpoint 0 7, .five 0 7 8] rfl
private def atomBlock1519to1534 : Segment Atom := Segment.leaf 15 [.five 0 7 9, .five 0 7 10, .five 0 7 11, .five 0 7 12, .five 0 7 13, .five 0 7 14, .five 0 7 15, .endpoint 0 8, .five 0 8 9, .five 0 8 10, .five 0 8 11, .five 0 8 12, .five 0 8 13, .five 0 8 14, .five 0 8 15] rfl
private def atomBlock1504to1534 : Segment Atom := Segment.join 30 atomBlock1504to1519 atomBlock1519to1534 rfl
private def atomBlock1534to1549 : Segment Atom := Segment.leaf 15 [.endpoint 0 9, .five 0 9 10, .five 0 9 11, .five 0 9 12, .five 0 9 13, .five 0 9 14, .five 0 9 15, .endpoint 0 10, .five 0 10 11, .five 0 10 12, .five 0 10 13, .five 0 10 14, .five 0 10 15, .endpoint 0 11, .five 0 11 12] rfl
private def atomBlock1549to1564 : Segment Atom := Segment.leaf 15 [.five 0 11 13, .five 0 11 14, .five 0 11 15, .endpoint 0 12, .five 0 12 13, .five 0 12 14, .five 0 12 15, .endpoint 0 13, .five 0 13 14, .five 0 13 15, .endpoint 0 14, .five 0 14 15, .endpoint 0 15, .endpoint 1 4, .five 1 4 5] rfl
private def atomBlock1534to1564 : Segment Atom := Segment.join 30 atomBlock1534to1549 atomBlock1549to1564 rfl
private def atomBlock1504to1564 : Segment Atom := Segment.join 60 atomBlock1504to1534 atomBlock1534to1564 rfl
private def atomBlock1444to1564 : Segment Atom := Segment.join 120 atomBlock1444to1504 atomBlock1504to1564 rfl
private def atomBlock1564to1579 : Segment Atom := Segment.leaf 15 [.five 1 4 6, .five 1 4 7, .five 1 4 8, .five 1 4 9, .five 1 4 10, .five 1 4 11, .five 1 4 12, .five 1 4 13, .five 1 4 14, .five 1 4 15, .endpoint 1 5, .five 1 5 6, .five 1 5 7, .five 1 5 8, .five 1 5 9] rfl
private def atomBlock1579to1594 : Segment Atom := Segment.leaf 15 [.five 1 5 10, .five 1 5 11, .five 1 5 12, .five 1 5 13, .five 1 5 14, .five 1 5 15, .endpoint 1 6, .five 1 6 7, .five 1 6 8, .five 1 6 9, .five 1 6 10, .five 1 6 11, .five 1 6 12, .five 1 6 13, .five 1 6 14] rfl
private def atomBlock1564to1594 : Segment Atom := Segment.join 30 atomBlock1564to1579 atomBlock1579to1594 rfl
private def atomBlock1594to1609 : Segment Atom := Segment.leaf 15 [.five 1 6 15, .endpoint 1 7, .five 1 7 8, .five 1 7 9, .five 1 7 10, .five 1 7 11, .five 1 7 12, .five 1 7 13, .five 1 7 14, .five 1 7 15, .endpoint 1 8, .five 1 8 9, .five 1 8 10, .five 1 8 11, .five 1 8 12] rfl
private def atomBlock1609to1624 : Segment Atom := Segment.leaf 15 [.five 1 8 13, .five 1 8 14, .five 1 8 15, .endpoint 1 9, .five 1 9 10, .five 1 9 11, .five 1 9 12, .five 1 9 13, .five 1 9 14, .five 1 9 15, .endpoint 1 10, .five 1 10 11, .five 1 10 12, .five 1 10 13, .five 1 10 14] rfl
private def atomBlock1594to1624 : Segment Atom := Segment.join 30 atomBlock1594to1609 atomBlock1609to1624 rfl
private def atomBlock1564to1624 : Segment Atom := Segment.join 60 atomBlock1564to1594 atomBlock1594to1624 rfl
private def atomBlock1624to1639 : Segment Atom := Segment.leaf 15 [.five 1 10 15, .endpoint 1 11, .five 1 11 12, .five 1 11 13, .five 1 11 14, .five 1 11 15, .endpoint 1 12, .five 1 12 13, .five 1 12 14, .five 1 12 15, .endpoint 1 13, .five 1 13 14, .five 1 13 15, .endpoint 1 14, .five 1 14 15] rfl
private def atomBlock1639to1654 : Segment Atom := Segment.leaf 15 [.endpoint 1 15, .endpoint 2 5, .five 2 5 6, .five 2 5 7, .five 2 5 8, .five 2 5 9, .five 2 5 10, .five 2 5 11, .five 2 5 12, .five 2 5 13, .five 2 5 14, .five 2 5 15, .endpoint 2 6, .five 2 6 7, .five 2 6 8] rfl
private def atomBlock1624to1654 : Segment Atom := Segment.join 30 atomBlock1624to1639 atomBlock1639to1654 rfl
private def atomBlock1654to1669 : Segment Atom := Segment.leaf 15 [.five 2 6 9, .five 2 6 10, .five 2 6 11, .five 2 6 12, .five 2 6 13, .five 2 6 14, .five 2 6 15, .endpoint 2 7, .five 2 7 8, .five 2 7 9, .five 2 7 10, .five 2 7 11, .five 2 7 12, .five 2 7 13, .five 2 7 14] rfl
private def atomBlock1669to1685 : Segment Atom := Segment.leaf 16 [.five 2 7 15, .endpoint 2 8, .five 2 8 9, .five 2 8 10, .five 2 8 11, .five 2 8 12, .five 2 8 13, .five 2 8 14, .five 2 8 15, .endpoint 2 9, .five 2 9 10, .five 2 9 11, .five 2 9 12, .five 2 9 13, .five 2 9 14, .five 2 9 15] rfl
private def atomBlock1654to1685 : Segment Atom := Segment.join 31 atomBlock1654to1669 atomBlock1669to1685 rfl
private def atomBlock1624to1685 : Segment Atom := Segment.join 61 atomBlock1624to1654 atomBlock1654to1685 rfl
private def atomBlock1564to1685 : Segment Atom := Segment.join 121 atomBlock1564to1624 atomBlock1624to1685 rfl
private def atomBlock1444to1685 : Segment Atom := Segment.join 241 atomBlock1444to1564 atomBlock1564to1685 rfl
private def atomBlock1685to1700 : Segment Atom := Segment.leaf 15 [.endpoint 2 10, .five 2 10 11, .five 2 10 12, .five 2 10 13, .five 2 10 14, .five 2 10 15, .endpoint 2 11, .five 2 11 12, .five 2 11 13, .five 2 11 14, .five 2 11 15, .endpoint 2 12, .five 2 12 13, .five 2 12 14, .five 2 12 15] rfl
private def atomBlock1700to1715 : Segment Atom := Segment.leaf 15 [.endpoint 2 13, .five 2 13 14, .five 2 13 15, .endpoint 2 14, .five 2 14 15, .endpoint 2 15, .endpoint 3 6, .five 3 6 7, .five 3 6 8, .five 3 6 9, .five 3 6 10, .five 3 6 11, .five 3 6 12, .five 3 6 13, .five 3 6 14] rfl
private def atomBlock1685to1715 : Segment Atom := Segment.join 30 atomBlock1685to1700 atomBlock1700to1715 rfl
private def atomBlock1715to1730 : Segment Atom := Segment.leaf 15 [.five 3 6 15, .endpoint 3 7, .five 3 7 8, .five 3 7 9, .five 3 7 10, .five 3 7 11, .five 3 7 12, .five 3 7 13, .five 3 7 14, .five 3 7 15, .endpoint 3 8, .five 3 8 9, .five 3 8 10, .five 3 8 11, .five 3 8 12] rfl
private def atomBlock1730to1745 : Segment Atom := Segment.leaf 15 [.five 3 8 13, .five 3 8 14, .five 3 8 15, .endpoint 3 9, .five 3 9 10, .five 3 9 11, .five 3 9 12, .five 3 9 13, .five 3 9 14, .five 3 9 15, .endpoint 3 10, .five 3 10 11, .five 3 10 12, .five 3 10 13, .five 3 10 14] rfl
private def atomBlock1715to1745 : Segment Atom := Segment.join 30 atomBlock1715to1730 atomBlock1730to1745 rfl
private def atomBlock1685to1745 : Segment Atom := Segment.join 60 atomBlock1685to1715 atomBlock1715to1745 rfl
private def atomBlock1745to1760 : Segment Atom := Segment.leaf 15 [.five 3 10 15, .endpoint 3 11, .five 3 11 12, .five 3 11 13, .five 3 11 14, .five 3 11 15, .endpoint 3 12, .five 3 12 13, .five 3 12 14, .five 3 12 15, .endpoint 3 13, .five 3 13 14, .five 3 13 15, .endpoint 3 14, .five 3 14 15] rfl
private def atomBlock1760to1775 : Segment Atom := Segment.leaf 15 [.endpoint 3 15, .endpoint 4 7, .five 4 7 8, .five 4 7 9, .five 4 7 10, .five 4 7 11, .five 4 7 12, .five 4 7 13, .five 4 7 14, .five 4 7 15, .endpoint 4 8, .five 4 8 9, .five 4 8 10, .five 4 8 11, .five 4 8 12] rfl
private def atomBlock1745to1775 : Segment Atom := Segment.join 30 atomBlock1745to1760 atomBlock1760to1775 rfl
private def atomBlock1775to1790 : Segment Atom := Segment.leaf 15 [.five 4 8 13, .five 4 8 14, .five 4 8 15, .endpoint 4 9, .five 4 9 10, .five 4 9 11, .five 4 9 12, .five 4 9 13, .five 4 9 14, .five 4 9 15, .endpoint 4 10, .five 4 10 11, .five 4 10 12, .five 4 10 13, .five 4 10 14] rfl
private def atomBlock1790to1805 : Segment Atom := Segment.leaf 15 [.five 4 10 15, .endpoint 4 11, .five 4 11 12, .five 4 11 13, .five 4 11 14, .five 4 11 15, .endpoint 4 12, .five 4 12 13, .five 4 12 14, .five 4 12 15, .endpoint 4 13, .five 4 13 14, .five 4 13 15, .endpoint 4 14, .five 4 14 15] rfl
private def atomBlock1775to1805 : Segment Atom := Segment.join 30 atomBlock1775to1790 atomBlock1790to1805 rfl
private def atomBlock1745to1805 : Segment Atom := Segment.join 60 atomBlock1745to1775 atomBlock1775to1805 rfl
private def atomBlock1685to1805 : Segment Atom := Segment.join 120 atomBlock1685to1745 atomBlock1745to1805 rfl
private def atomBlock1805to1820 : Segment Atom := Segment.leaf 15 [.endpoint 4 15, .endpoint 5 8, .five 5 8 9, .five 5 8 10, .five 5 8 11, .five 5 8 12, .five 5 8 13, .five 5 8 14, .five 5 8 15, .endpoint 5 9, .five 5 9 10, .five 5 9 11, .five 5 9 12, .five 5 9 13, .five 5 9 14] rfl
private def atomBlock1820to1835 : Segment Atom := Segment.leaf 15 [.five 5 9 15, .endpoint 5 10, .five 5 10 11, .five 5 10 12, .five 5 10 13, .five 5 10 14, .five 5 10 15, .endpoint 5 11, .five 5 11 12, .five 5 11 13, .five 5 11 14, .five 5 11 15, .endpoint 5 12, .five 5 12 13, .five 5 12 14] rfl
private def atomBlock1805to1835 : Segment Atom := Segment.join 30 atomBlock1805to1820 atomBlock1820to1835 rfl
private def atomBlock1835to1850 : Segment Atom := Segment.leaf 15 [.five 5 12 15, .endpoint 5 13, .five 5 13 14, .five 5 13 15, .endpoint 5 14, .five 5 14 15, .endpoint 5 15, .endpoint 6 9, .five 6 9 10, .five 6 9 11, .five 6 9 12, .five 6 9 13, .five 6 9 14, .five 6 9 15, .endpoint 6 10] rfl
private def atomBlock1850to1865 : Segment Atom := Segment.leaf 15 [.five 6 10 11, .five 6 10 12, .five 6 10 13, .five 6 10 14, .five 6 10 15, .endpoint 6 11, .five 6 11 12, .five 6 11 13, .five 6 11 14, .five 6 11 15, .endpoint 6 12, .five 6 12 13, .five 6 12 14, .five 6 12 15, .endpoint 6 13] rfl
private def atomBlock1835to1865 : Segment Atom := Segment.join 30 atomBlock1835to1850 atomBlock1850to1865 rfl
private def atomBlock1805to1865 : Segment Atom := Segment.join 60 atomBlock1805to1835 atomBlock1835to1865 rfl
private def atomBlock1865to1880 : Segment Atom := Segment.leaf 15 [.five 6 13 14, .five 6 13 15, .endpoint 6 14, .five 6 14 15, .endpoint 6 15, .endpoint 7 10, .five 7 10 11, .five 7 10 12, .five 7 10 13, .five 7 10 14, .five 7 10 15, .endpoint 7 11, .five 7 11 12, .five 7 11 13, .five 7 11 14] rfl
private def atomBlock1880to1895 : Segment Atom := Segment.leaf 15 [.five 7 11 15, .endpoint 7 12, .five 7 12 13, .five 7 12 14, .five 7 12 15, .endpoint 7 13, .five 7 13 14, .five 7 13 15, .endpoint 7 14, .five 7 14 15, .endpoint 7 15, .endpoint 8 11, .five 8 11 12, .five 8 11 13, .five 8 11 14] rfl
private def atomBlock1865to1895 : Segment Atom := Segment.join 30 atomBlock1865to1880 atomBlock1880to1895 rfl
private def atomBlock1895to1910 : Segment Atom := Segment.leaf 15 [.five 8 11 15, .endpoint 8 12, .five 8 12 13, .five 8 12 14, .five 8 12 15, .endpoint 8 13, .five 8 13 14, .five 8 13 15, .endpoint 8 14, .five 8 14 15, .endpoint 8 15, .endpoint 9 12, .five 9 12 13, .five 9 12 14, .five 9 12 15] rfl
private def atomBlock1910to1926 : Segment Atom := Segment.leaf 16 [.endpoint 9 13, .five 9 13 14, .five 9 13 15, .endpoint 9 14, .five 9 14 15, .endpoint 9 15, .endpoint 10 13, .five 10 13 14, .five 10 13 15, .endpoint 10 14, .five 10 14 15, .endpoint 10 15, .endpoint 11 14, .five 11 14 15, .endpoint 11 15, .endpoint 12 15] rfl
private def atomBlock1895to1926 : Segment Atom := Segment.join 31 atomBlock1895to1910 atomBlock1910to1926 rfl
private def atomBlock1865to1926 : Segment Atom := Segment.join 61 atomBlock1865to1895 atomBlock1895to1926 rfl
private def atomBlock1805to1926 : Segment Atom := Segment.join 121 atomBlock1805to1865 atomBlock1865to1926 rfl
private def atomBlock1685to1926 : Segment Atom := Segment.join 241 atomBlock1685to1805 atomBlock1805to1926 rfl
private def atomBlock1444to1926 : Segment Atom := Segment.join 482 atomBlock1444to1685 atomBlock1685to1926 rfl
private def atomBlock963to1926 : Segment Atom := Segment.join 963 atomBlock963to1444 atomBlock1444to1926 rfl
private def atomBlock0to1926 : Segment Atom := Segment.join 1926 atomBlock0to963 atomBlock963to1926 rfl
private def fastTab (x : Atom) : Option Atom := atomBlock0to1926.lookup x.index
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tabRead_eq_fastTab (x : Atom) : tabRead x = fastTab x := by
  apply Eq.trans (b := atomBlock0to1926.values[x.index]?)
  · exact arrayReadOfListEq _ _ rfl _
  · exact atomBlock0to1926.lookup_eq _

end Original

namespace Compacted

private def entries : Array Atom := #[
  .unused, .orient 0 1 2, .orient 0 1 3, .orient 0 1 4, .orient 0 1 5, .orient 0 1 6, .orient 0 1 7, .orient 0 1 8,
  .orient 0 1 9, .orient 0 1 10, .orient 0 1 11, .orient 0 1 12, .orient 0 1 13, .orient 0 1 14, .orient 0 1 15, .orient 0 2 3,
  .orient 0 2 4, .orient 0 2 5, .orient 0 2 6, .orient 0 2 7, .orient 0 2 8, .orient 0 2 9, .orient 0 2 10, .orient 0 2 11,
  .orient 0 2 12, .orient 0 2 13, .orient 0 2 14, .orient 0 2 15, .orient 0 3 4, .orient 0 3 5, .orient 0 3 6, .orient 0 3 7,
  .orient 0 3 8, .orient 0 3 9, .orient 0 3 10, .orient 0 3 11, .orient 0 3 12, .orient 0 3 13, .orient 0 3 14, .orient 0 3 15,
  .orient 0 4 5, .orient 0 4 6, .orient 0 4 7, .orient 0 4 8, .orient 0 4 9, .orient 0 4 10, .orient 0 4 11, .orient 0 4 12,
  .orient 0 4 13, .orient 0 4 14, .orient 0 4 15, .orient 0 5 6, .orient 0 5 7, .orient 0 5 8, .orient 0 5 9, .orient 0 5 10,
  .orient 0 5 11, .orient 0 5 12, .orient 0 5 13, .orient 0 5 14, .orient 0 5 15, .orient 0 6 7, .orient 0 6 8, .orient 0 6 9,
  .orient 0 6 10, .orient 0 6 11, .orient 0 6 12, .orient 0 6 13, .orient 0 6 14, .orient 0 6 15, .orient 0 7 8, .orient 0 7 9,
  .orient 0 7 10, .orient 0 7 11, .orient 0 7 12, .orient 0 7 13, .orient 0 7 14, .orient 0 7 15, .orient 0 8 9, .orient 0 8 10,
  .orient 0 8 11, .orient 0 8 12, .orient 0 8 13, .orient 0 8 14, .orient 0 8 15, .orient 0 9 10, .orient 0 9 11, .orient 0 9 12,
  .orient 0 9 13, .orient 0 9 14, .orient 0 9 15, .orient 0 10 11, .orient 0 10 12, .orient 0 10 13, .orient 0 10 14, .orient 0 10 15,
  .orient 0 11 12, .orient 0 11 13, .orient 0 11 14, .orient 0 11 15, .orient 0 12 13, .orient 0 12 14, .orient 0 12 15, .orient 0 13 14,
  .orient 0 13 15, .orient 0 14 15, .orient 1 2 3, .orient 1 2 4, .orient 1 2 5, .orient 1 2 6, .orient 1 2 7, .orient 1 2 8,
  .orient 1 2 9, .orient 1 2 10, .orient 1 2 11, .orient 1 2 12, .orient 1 2 13, .orient 1 2 14, .orient 1 2 15, .orient 1 3 4,
  .orient 1 3 5, .orient 1 3 6, .orient 1 3 7, .orient 1 3 8, .orient 1 3 9, .orient 1 3 10, .orient 1 3 11, .orient 1 3 12,
  .orient 1 3 13, .orient 1 3 14, .orient 1 3 15, .orient 1 4 5, .orient 1 4 6, .orient 1 4 7, .orient 1 4 8, .orient 1 4 9,
  .orient 1 4 10, .orient 1 4 11, .orient 1 4 12, .orient 1 4 13, .orient 1 4 14, .orient 1 4 15, .orient 1 5 6, .orient 1 5 7,
  .orient 1 5 8, .orient 1 5 9, .orient 1 5 10, .orient 1 5 11, .orient 1 5 12, .orient 1 5 13, .orient 1 5 14, .orient 1 5 15,
  .orient 1 6 7, .orient 1 6 8, .orient 1 6 9, .orient 1 6 10, .orient 1 6 11, .orient 1 6 12, .orient 1 6 13, .orient 1 6 14,
  .orient 1 6 15, .orient 1 7 8, .orient 1 7 9, .orient 1 7 10, .orient 1 7 11, .orient 1 7 12, .orient 1 7 13, .orient 1 7 14,
  .orient 1 7 15, .orient 1 8 9, .orient 1 8 10, .orient 1 8 11, .orient 1 8 12, .orient 1 8 13, .orient 1 8 14, .orient 1 8 15,
  .orient 1 9 10, .orient 1 9 11, .orient 1 9 12, .orient 1 9 13, .orient 1 9 14, .orient 1 9 15, .orient 1 10 11, .orient 1 10 12,
  .orient 1 10 13, .orient 1 10 14, .orient 1 10 15, .orient 1 11 12, .orient 1 11 13, .orient 1 11 14, .orient 1 11 15, .orient 1 12 13,
  .orient 1 12 14, .orient 1 12 15, .orient 1 13 14, .orient 1 13 15, .orient 1 14 15, .orient 2 3 4, .orient 2 3 5, .orient 2 3 6,
  .orient 2 3 7, .orient 2 3 8, .orient 2 3 9, .orient 2 3 10, .orient 2 3 11, .orient 2 3 12, .orient 2 3 13, .orient 2 3 14,
  .orient 2 3 15, .orient 2 4 5, .orient 2 4 6, .orient 2 4 7, .orient 2 4 8, .orient 2 4 9, .orient 2 4 10, .orient 2 4 11,
  .orient 2 4 12, .orient 2 4 13, .orient 2 4 14, .orient 2 4 15, .orient 2 5 6, .orient 2 5 7, .orient 2 5 8, .orient 2 5 9,
  .orient 2 5 10, .orient 2 5 11, .orient 2 5 12, .orient 2 5 13, .orient 2 5 14, .orient 2 5 15, .orient 2 6 7, .orient 2 6 8,
  .orient 2 6 9, .orient 2 6 10, .orient 2 6 11, .orient 2 6 12, .orient 2 6 13, .orient 2 6 14, .orient 2 6 15, .orient 2 7 8,
  .orient 2 7 9, .orient 2 7 10, .orient 2 7 11, .orient 2 7 12, .orient 2 7 13, .orient 2 7 14, .orient 2 7 15, .orient 2 8 9,
  .orient 2 8 10, .orient 2 8 11, .orient 2 8 12, .orient 2 8 13, .orient 2 8 14, .orient 2 8 15, .orient 2 9 10, .orient 2 9 11,
  .orient 2 9 12, .orient 2 9 13, .orient 2 9 14, .orient 2 9 15, .orient 2 10 11, .orient 2 10 12, .orient 2 10 13, .orient 2 10 14,
  .orient 2 10 15, .orient 2 11 12, .orient 2 11 13, .orient 2 11 14, .orient 2 11 15, .orient 2 12 13, .orient 2 12 14, .orient 2 12 15,
  .orient 2 13 14, .orient 2 13 15, .orient 2 14 15, .orient 3 4 5, .orient 3 4 6, .orient 3 4 7, .orient 3 4 8, .orient 3 4 9,
  .orient 3 4 10, .orient 3 4 11, .orient 3 4 12, .orient 3 4 13, .orient 3 4 14, .orient 3 4 15, .orient 3 5 6, .orient 3 5 7,
  .orient 3 5 8, .orient 3 5 9, .orient 3 5 10, .orient 3 5 11, .orient 3 5 12, .orient 3 5 13, .orient 3 5 14, .orient 3 5 15,
  .orient 3 6 7, .orient 3 6 8, .orient 3 6 9, .orient 3 6 10, .orient 3 6 11, .orient 3 6 12, .orient 3 6 13, .orient 3 6 14,
  .orient 3 6 15, .orient 3 7 8, .orient 3 7 9, .orient 3 7 10, .orient 3 7 11, .orient 3 7 12, .orient 3 7 13, .orient 3 7 14,
  .orient 3 7 15, .orient 3 8 9, .orient 3 8 10, .orient 3 8 11, .orient 3 8 12, .orient 3 8 13, .orient 3 8 14, .orient 3 8 15,
  .orient 3 9 10, .orient 3 9 11, .orient 3 9 12, .orient 3 9 13, .orient 3 9 14, .orient 3 9 15, .orient 3 10 11, .orient 3 10 12,
  .orient 3 10 13, .orient 3 10 14, .orient 3 10 15, .orient 3 11 12, .orient 3 11 13, .orient 3 11 14, .orient 3 11 15, .orient 3 12 13,
  .orient 3 12 14, .orient 3 12 15, .orient 3 13 14, .orient 3 13 15, .orient 3 14 15, .orient 4 5 6, .orient 4 5 7, .orient 4 5 8,
  .orient 4 5 9, .orient 4 5 10, .orient 4 5 11, .orient 4 5 12, .orient 4 5 13, .orient 4 5 14, .orient 4 5 15, .orient 4 6 7,
  .orient 4 6 8, .orient 4 6 9, .orient 4 6 10, .orient 4 6 11, .orient 4 6 12, .orient 4 6 13, .orient 4 6 14, .orient 4 6 15,
  .orient 4 7 8, .orient 4 7 9, .orient 4 7 10, .orient 4 7 11, .orient 4 7 12, .orient 4 7 13, .orient 4 7 14, .orient 4 7 15,
  .orient 4 8 9, .orient 4 8 10, .orient 4 8 11, .orient 4 8 12, .orient 4 8 13, .orient 4 8 14, .orient 4 8 15, .orient 4 9 10,
  .orient 4 9 11, .orient 4 9 12, .orient 4 9 13, .orient 4 9 14, .orient 4 9 15, .orient 4 10 11, .orient 4 10 12, .orient 4 10 13,
  .orient 4 10 14, .orient 4 10 15, .orient 4 11 12, .orient 4 11 13, .orient 4 11 14, .orient 4 11 15, .orient 4 12 13, .orient 4 12 14,
  .orient 4 12 15, .orient 4 13 14, .orient 4 13 15, .orient 4 14 15, .orient 5 6 7, .orient 5 6 8, .orient 5 6 9, .orient 5 6 10,
  .orient 5 6 11, .orient 5 6 12, .orient 5 6 13, .orient 5 6 14, .orient 5 6 15, .orient 5 7 8, .orient 5 7 9, .orient 5 7 10,
  .orient 5 7 11, .orient 5 7 12, .orient 5 7 13, .orient 5 7 14, .orient 5 7 15, .orient 5 8 9, .orient 5 8 10, .orient 5 8 11,
  .orient 5 8 12, .orient 5 8 13, .orient 5 8 14, .orient 5 8 15, .orient 5 9 10, .orient 5 9 11, .orient 5 9 12, .orient 5 9 13,
  .orient 5 9 14, .orient 5 9 15, .orient 5 10 11, .orient 5 10 12, .orient 5 10 13, .orient 5 10 14, .orient 5 10 15, .orient 5 11 12,
  .orient 5 11 13, .orient 5 11 14, .orient 5 11 15, .orient 5 12 13, .orient 5 12 14, .orient 5 12 15, .orient 5 13 14, .orient 5 13 15,
  .orient 5 14 15, .orient 6 7 8, .orient 6 7 9, .orient 6 7 10, .orient 6 7 11, .orient 6 7 12, .orient 6 7 13, .orient 6 7 14,
  .orient 6 7 15, .orient 6 8 9, .orient 6 8 10, .orient 6 8 11, .orient 6 8 12, .orient 6 8 13, .orient 6 8 14, .orient 6 8 15,
  .orient 6 9 10, .orient 6 9 11, .orient 6 9 12, .orient 6 9 13, .orient 6 9 14, .orient 6 9 15, .orient 6 10 11, .orient 6 10 12,
  .orient 6 10 13, .orient 6 10 14, .orient 6 10 15, .orient 6 11 12, .orient 6 11 13, .orient 6 11 14, .orient 6 11 15, .orient 6 12 13,
  .orient 6 12 14, .orient 6 12 15, .orient 6 13 14, .orient 6 13 15, .orient 6 14 15, .orient 7 8 9, .orient 7 8 10, .orient 7 8 11,
  .orient 7 8 12, .orient 7 8 13, .orient 7 8 14, .orient 7 8 15, .orient 7 9 10, .orient 7 9 11, .orient 7 9 12, .orient 7 9 13,
  .orient 7 9 14, .orient 7 9 15, .orient 7 10 11, .orient 7 10 12, .orient 7 10 13, .orient 7 10 14, .orient 7 10 15, .orient 7 11 12,
  .orient 7 11 13, .orient 7 11 14, .orient 7 11 15, .orient 7 12 13, .orient 7 12 14, .orient 7 12 15, .orient 7 13 14, .orient 7 13 15,
  .orient 7 14 15, .orient 8 9 10, .orient 8 9 11, .orient 8 9 12, .orient 8 9 13, .orient 8 9 14, .orient 8 9 15, .orient 8 10 11,
  .orient 8 10 12, .orient 8 10 13, .orient 8 10 14, .orient 8 10 15, .orient 8 11 12, .orient 8 11 13, .orient 8 11 14, .orient 8 11 15,
  .orient 8 12 13, .orient 8 12 14, .orient 8 12 15, .orient 8 13 14, .orient 8 13 15, .orient 8 14 15, .orient 9 10 11, .orient 9 10 12,
  .orient 9 10 13, .orient 9 10 14, .orient 9 10 15, .orient 9 11 12, .orient 9 11 13, .orient 9 11 14, .orient 9 11 15, .orient 9 12 13,
  .orient 9 12 14, .orient 9 12 15, .orient 9 13 14, .orient 9 13 15, .orient 9 14 15, .orient 10 11 12, .orient 10 11 13, .orient 10 11 14,
  .orient 10 11 15, .orient 10 12 13, .orient 10 12 14, .orient 10 12 15, .orient 10 13 14, .orient 10 13 15, .orient 10 14 15, .orient 11 12 13,
  .orient 11 12 14, .orient 11 12 15, .orient 11 13 14, .orient 11 13 15, .orient 11 14 15, .orient 12 13 14, .orient 12 13 15, .orient 12 14 15,
  .orient 13 14 15, .upper 0 2 3, .lower 0 2 3, .upper 0 2 4, .lower 0 2 4, .upper 0 2 5, .lower 0 2 5, .upper 0 2 6,
  .lower 0 2 6, .upper 0 2 7, .lower 0 2 7, .upper 0 2 8, .lower 0 2 8, .upper 0 2 9, .lower 0 2 9, .upper 0 2 10,
  .lower 0 2 10, .upper 0 2 11, .lower 0 2 11, .upper 0 2 12, .lower 0 2 12, .upper 0 2 13, .lower 0 2 13, .upper 0 2 14,
  .lower 0 2 14, .upper 0 2 15, .lower 0 2 15, .upper 0 3 4, .lower 0 3 4, .upper 0 3 5, .lower 0 3 5, .upper 0 3 6,
  .lower 0 3 6, .upper 0 3 7, .lower 0 3 7, .upper 0 3 8, .lower 0 3 8, .upper 0 3 9, .lower 0 3 9, .upper 0 3 10,
  .lower 0 3 10, .upper 0 3 11, .lower 0 3 11, .upper 0 3 12, .lower 0 3 12, .upper 0 3 13, .lower 0 3 13, .upper 0 3 14,
  .lower 0 3 14, .upper 0 3 15, .lower 0 3 15, .upper 0 4 5, .lower 0 4 5, .upper 0 4 6, .lower 0 4 6, .upper 0 4 7,
  .lower 0 4 7, .upper 0 4 8, .lower 0 4 8, .upper 0 4 9, .lower 0 4 9, .upper 0 4 10, .lower 0 4 10, .upper 0 4 11,
  .lower 0 4 11, .upper 0 4 12, .lower 0 4 12, .upper 0 4 13, .lower 0 4 13, .upper 0 4 14, .lower 0 4 14, .upper 0 4 15,
  .lower 0 4 15, .upper 0 5 6, .lower 0 5 6, .upper 0 5 7, .lower 0 5 7, .upper 0 5 8, .lower 0 5 8, .upper 0 5 9,
  .lower 0 5 9, .upper 0 5 10, .lower 0 5 10, .upper 0 5 11, .lower 0 5 11, .upper 0 5 12, .lower 0 5 12, .upper 0 5 13,
  .lower 0 5 13, .upper 0 5 14, .lower 0 5 14, .upper 0 5 15, .lower 0 5 15, .upper 0 6 7, .lower 0 6 7, .upper 0 6 8,
  .lower 0 6 8, .upper 0 6 9, .lower 0 6 9, .upper 0 6 10, .lower 0 6 10, .upper 0 6 11, .lower 0 6 11, .upper 0 6 12,
  .lower 0 6 12, .upper 0 6 13, .lower 0 6 13, .upper 0 6 14, .lower 0 6 14, .upper 0 6 15, .lower 0 6 15, .upper 0 7 8,
  .lower 0 7 8, .upper 0 7 9, .lower 0 7 9, .upper 0 7 10, .lower 0 7 10, .upper 0 7 11, .lower 0 7 11, .upper 0 7 12,
  .lower 0 7 12, .upper 0 7 13, .lower 0 7 13, .upper 0 7 14, .lower 0 7 14, .upper 0 7 15, .lower 0 7 15, .upper 0 8 9,
  .lower 0 8 9, .upper 0 8 10, .lower 0 8 10, .upper 0 8 11, .lower 0 8 11, .upper 0 8 12, .lower 0 8 12, .upper 0 8 13,
  .lower 0 8 13, .upper 0 8 14, .lower 0 8 14, .upper 0 8 15, .lower 0 8 15, .upper 0 9 10, .lower 0 9 10, .upper 0 9 11,
  .lower 0 9 11, .upper 0 9 12, .lower 0 9 12, .upper 0 9 13, .lower 0 9 13, .upper 0 9 14, .lower 0 9 14, .upper 0 9 15,
  .lower 0 9 15, .upper 0 10 11, .lower 0 10 11, .upper 0 10 12, .lower 0 10 12, .upper 0 10 13, .lower 0 10 13, .upper 0 10 14,
  .lower 0 10 14, .upper 0 10 15, .lower 0 10 15, .upper 0 11 12, .lower 0 11 12, .upper 0 11 13, .lower 0 11 13, .upper 0 11 14,
  .lower 0 11 14, .upper 0 11 15, .lower 0 11 15, .upper 0 12 13, .lower 0 12 13, .upper 0 12 14, .lower 0 12 14, .upper 0 12 15,
  .lower 0 12 15, .upper 0 13 14, .lower 0 13 14, .upper 0 13 15, .lower 0 13 15, .upper 0 14 15, .lower 0 14 15, .upper 1 3 4,
  .lower 1 3 4, .upper 1 3 5, .lower 1 3 5, .upper 1 3 6, .lower 1 3 6, .upper 1 3 7, .lower 1 3 7, .upper 1 3 8,
  .lower 1 3 8, .upper 1 3 9, .lower 1 3 9, .upper 1 3 10, .lower 1 3 10, .upper 1 3 11, .lower 1 3 11, .upper 1 3 12,
  .lower 1 3 12, .upper 1 3 13, .lower 1 3 13, .upper 1 3 14, .lower 1 3 14, .upper 1 3 15, .lower 1 3 15, .upper 1 4 5,
  .lower 1 4 5, .upper 1 4 6, .lower 1 4 6, .upper 1 4 7, .lower 1 4 7, .upper 1 4 8, .lower 1 4 8, .upper 1 4 9,
  .lower 1 4 9, .upper 1 4 10, .lower 1 4 10, .upper 1 4 11, .lower 1 4 11, .upper 1 4 12, .lower 1 4 12, .upper 1 4 13,
  .lower 1 4 13, .upper 1 4 14, .lower 1 4 14, .upper 1 4 15, .lower 1 4 15, .upper 1 5 6, .lower 1 5 6, .upper 1 5 7,
  .lower 1 5 7, .upper 1 5 8, .lower 1 5 8, .upper 1 5 9, .lower 1 5 9, .upper 1 5 10, .lower 1 5 10, .upper 1 5 11,
  .lower 1 5 11, .upper 1 5 12, .lower 1 5 12, .upper 1 5 13, .lower 1 5 13, .upper 1 5 14, .lower 1 5 14, .upper 1 5 15,
  .lower 1 5 15, .upper 1 6 7, .lower 1 6 7, .upper 1 6 8, .lower 1 6 8, .upper 1 6 9, .lower 1 6 9, .upper 1 6 10,
  .lower 1 6 10, .upper 1 6 11, .lower 1 6 11, .upper 1 6 12, .lower 1 6 12, .upper 1 6 13, .lower 1 6 13, .upper 1 6 14,
  .lower 1 6 14, .upper 1 6 15, .lower 1 6 15, .upper 1 7 8, .lower 1 7 8, .upper 1 7 9, .lower 1 7 9, .upper 1 7 10,
  .lower 1 7 10, .upper 1 7 11, .lower 1 7 11, .upper 1 7 12, .lower 1 7 12, .upper 1 7 13, .lower 1 7 13, .upper 1 7 14,
  .lower 1 7 14, .upper 1 7 15, .lower 1 7 15, .upper 1 8 9, .lower 1 8 9, .upper 1 8 10, .lower 1 8 10, .upper 1 8 11,
  .lower 1 8 11, .upper 1 8 12, .lower 1 8 12, .upper 1 8 13, .lower 1 8 13, .upper 1 8 14, .lower 1 8 14, .upper 1 8 15,
  .lower 1 8 15, .upper 1 9 10, .lower 1 9 10, .upper 1 9 11, .lower 1 9 11, .upper 1 9 12, .lower 1 9 12, .upper 1 9 13,
  .lower 1 9 13, .upper 1 9 14, .lower 1 9 14, .upper 1 9 15, .lower 1 9 15, .upper 1 10 11, .lower 1 10 11, .upper 1 10 12,
  .lower 1 10 12, .upper 1 10 13, .lower 1 10 13, .upper 1 10 14, .lower 1 10 14, .upper 1 10 15, .lower 1 10 15, .upper 1 11 12,
  .lower 1 11 12, .upper 1 11 13, .lower 1 11 13, .upper 1 11 14, .lower 1 11 14, .upper 1 11 15, .lower 1 11 15, .upper 1 12 13,
  .lower 1 12 13, .upper 1 12 14, .lower 1 12 14, .upper 1 12 15, .lower 1 12 15, .upper 1 13 14, .lower 1 13 14, .upper 1 13 15,
  .lower 1 13 15, .upper 1 14 15, .lower 1 14 15, .upper 2 4 5, .lower 2 4 5, .upper 2 4 6, .lower 2 4 6, .upper 2 4 7,
  .lower 2 4 7, .upper 2 4 8, .lower 2 4 8, .upper 2 4 9, .lower 2 4 9, .upper 2 4 10, .lower 2 4 10, .upper 2 4 11,
  .lower 2 4 11, .upper 2 4 12, .lower 2 4 12, .upper 2 4 13, .lower 2 4 13, .upper 2 4 14, .lower 2 4 14, .upper 2 4 15,
  .lower 2 4 15, .upper 2 5 6, .lower 2 5 6, .upper 2 5 7, .lower 2 5 7, .upper 2 5 8, .lower 2 5 8, .upper 2 5 9,
  .lower 2 5 9, .upper 2 5 10, .lower 2 5 10, .upper 2 5 11, .lower 2 5 11, .upper 2 5 12, .lower 2 5 12, .upper 2 5 13,
  .lower 2 5 13, .upper 2 5 14, .lower 2 5 14, .upper 2 5 15, .lower 2 5 15, .upper 2 6 7, .lower 2 6 7, .upper 2 6 8,
  .lower 2 6 8, .upper 2 6 9, .lower 2 6 9, .upper 2 6 10, .lower 2 6 10, .upper 2 6 11, .lower 2 6 11, .upper 2 6 12,
  .lower 2 6 12, .upper 2 6 13, .lower 2 6 13, .upper 2 6 14, .lower 2 6 14, .upper 2 6 15, .lower 2 6 15, .upper 2 7 8,
  .lower 2 7 8, .upper 2 7 9, .lower 2 7 9, .upper 2 7 10, .lower 2 7 10, .upper 2 7 11, .lower 2 7 11, .upper 2 7 12,
  .lower 2 7 12, .upper 2 7 13, .lower 2 7 13, .upper 2 7 14, .lower 2 7 14, .upper 2 7 15, .lower 2 7 15, .upper 2 8 9,
  .lower 2 8 9, .upper 2 8 10, .lower 2 8 10, .upper 2 8 11, .lower 2 8 11, .upper 2 8 12, .lower 2 8 12, .upper 2 8 13,
  .lower 2 8 13, .upper 2 8 14, .lower 2 8 14, .upper 2 8 15, .lower 2 8 15, .upper 2 9 10, .lower 2 9 10, .upper 2 9 11,
  .lower 2 9 11, .upper 2 9 12, .lower 2 9 12, .upper 2 9 13, .lower 2 9 13, .upper 2 9 14, .lower 2 9 14, .upper 2 9 15,
  .lower 2 9 15, .upper 2 10 11, .lower 2 10 11, .upper 2 10 12, .lower 2 10 12, .upper 2 10 13, .lower 2 10 13, .upper 2 10 14,
  .lower 2 10 14, .upper 2 10 15, .lower 2 10 15, .upper 2 11 12, .lower 2 11 12, .upper 2 11 13, .lower 2 11 13, .upper 2 11 14,
  .lower 2 11 14, .upper 2 11 15, .lower 2 11 15, .upper 2 12 13, .lower 2 12 13, .upper 2 12 14, .lower 2 12 14, .upper 2 12 15,
  .lower 2 12 15, .upper 2 13 14, .lower 2 13 14, .upper 2 13 15, .lower 2 13 15, .upper 2 14 15, .lower 2 14 15, .upper 3 5 6,
  .lower 3 5 6, .upper 3 5 7, .lower 3 5 7, .upper 3 5 8, .lower 3 5 8, .upper 3 5 9, .lower 3 5 9, .upper 3 5 10,
  .lower 3 5 10, .upper 3 5 11, .lower 3 5 11, .upper 3 5 12, .lower 3 5 12, .upper 3 5 13, .lower 3 5 13, .upper 3 5 14,
  .lower 3 5 14, .upper 3 5 15, .lower 3 5 15, .upper 3 6 7, .lower 3 6 7, .upper 3 6 8, .lower 3 6 8, .upper 3 6 9,
  .lower 3 6 9, .upper 3 6 10, .lower 3 6 10, .upper 3 6 11, .lower 3 6 11, .upper 3 6 12, .lower 3 6 12, .upper 3 6 13,
  .lower 3 6 13, .upper 3 6 14, .lower 3 6 14, .upper 3 6 15, .lower 3 6 15, .upper 3 7 8, .lower 3 7 8, .upper 3 7 9,
  .lower 3 7 9, .upper 3 7 10, .lower 3 7 10, .upper 3 7 11, .lower 3 7 11, .upper 3 7 12, .lower 3 7 12, .upper 3 7 13,
  .lower 3 7 13, .upper 3 7 14, .lower 3 7 14, .upper 3 7 15, .lower 3 7 15, .upper 3 8 9, .lower 3 8 9, .upper 3 8 10,
  .lower 3 8 10, .upper 3 8 11, .lower 3 8 11, .upper 3 8 12, .lower 3 8 12, .upper 3 8 13, .lower 3 8 13, .upper 3 8 14,
  .lower 3 8 14, .upper 3 8 15, .lower 3 8 15, .upper 3 9 10, .lower 3 9 10, .upper 3 9 11, .lower 3 9 11, .upper 3 9 12,
  .lower 3 9 12, .upper 3 9 13, .lower 3 9 13, .upper 3 9 14, .lower 3 9 14, .upper 3 9 15, .lower 3 9 15, .upper 3 10 11,
  .lower 3 10 11, .upper 3 10 12, .lower 3 10 12, .upper 3 10 13, .lower 3 10 13, .upper 3 10 14, .lower 3 10 14, .upper 3 10 15,
  .lower 3 10 15, .upper 3 11 12, .lower 3 11 12, .upper 3 11 13, .lower 3 11 13, .upper 3 11 14, .lower 3 11 14, .upper 3 11 15,
  .lower 3 11 15, .upper 3 12 13, .lower 3 12 13, .upper 3 12 14, .lower 3 12 14, .upper 3 12 15, .lower 3 12 15, .upper 3 13 14,
  .lower 3 13 14, .upper 3 13 15, .lower 3 13 15, .upper 3 14 15, .lower 3 14 15, .upper 4 6 7, .lower 4 6 7, .upper 4 6 8,
  .lower 4 6 8, .upper 4 6 9, .lower 4 6 9, .upper 4 6 10, .lower 4 6 10, .upper 4 6 11, .lower 4 6 11, .upper 4 6 12,
  .lower 4 6 12, .upper 4 6 13, .lower 4 6 13, .upper 4 6 14, .lower 4 6 14, .upper 4 6 15, .lower 4 6 15, .upper 4 7 8,
  .lower 4 7 8, .upper 4 7 9, .lower 4 7 9, .upper 4 7 10, .lower 4 7 10, .upper 4 7 11, .lower 4 7 11, .upper 4 7 12,
  .lower 4 7 12, .upper 4 7 13, .lower 4 7 13, .upper 4 7 14, .lower 4 7 14, .upper 4 7 15, .lower 4 7 15, .upper 4 8 9,
  .lower 4 8 9, .upper 4 8 10, .lower 4 8 10, .upper 4 8 11, .lower 4 8 11, .upper 4 8 12, .lower 4 8 12, .upper 4 8 13,
  .lower 4 8 13, .upper 4 8 14, .lower 4 8 14, .upper 4 8 15, .lower 4 8 15, .upper 4 9 10, .lower 4 9 10, .upper 4 9 11,
  .lower 4 9 11, .upper 4 9 12, .lower 4 9 12, .upper 4 9 13, .lower 4 9 13, .upper 4 9 14, .lower 4 9 14, .upper 4 9 15,
  .lower 4 9 15, .upper 4 10 11, .lower 4 10 11, .upper 4 10 12, .lower 4 10 12, .upper 4 10 13, .lower 4 10 13, .upper 4 10 14,
  .lower 4 10 14, .upper 4 10 15, .lower 4 10 15, .upper 4 11 12, .lower 4 11 12, .upper 4 11 13, .lower 4 11 13, .upper 4 11 14,
  .lower 4 11 14, .upper 4 11 15, .lower 4 11 15, .upper 4 12 13, .lower 4 12 13, .upper 4 12 14, .lower 4 12 14, .upper 4 12 15,
  .lower 4 12 15, .upper 4 13 14, .lower 4 13 14, .upper 4 13 15, .lower 4 13 15, .upper 4 14 15, .lower 4 14 15, .upper 5 7 8,
  .lower 5 7 8, .upper 5 7 9, .lower 5 7 9, .upper 5 7 10, .lower 5 7 10, .upper 5 7 11, .lower 5 7 11, .upper 5 7 12,
  .lower 5 7 12, .upper 5 7 13, .lower 5 7 13, .upper 5 7 14, .lower 5 7 14, .upper 5 7 15, .lower 5 7 15, .upper 5 8 9,
  .lower 5 8 9, .upper 5 8 10, .lower 5 8 10, .upper 5 8 11, .lower 5 8 11, .upper 5 8 12, .lower 5 8 12, .upper 5 8 13,
  .lower 5 8 13, .upper 5 8 14, .lower 5 8 14, .upper 5 8 15, .lower 5 8 15, .upper 5 9 10, .lower 5 9 10, .upper 5 9 11,
  .lower 5 9 11, .upper 5 9 12, .lower 5 9 12, .upper 5 9 13, .lower 5 9 13, .upper 5 9 14, .lower 5 9 14, .upper 5 9 15,
  .lower 5 9 15, .upper 5 10 11, .lower 5 10 11, .upper 5 10 12, .lower 5 10 12, .upper 5 10 13, .lower 5 10 13, .upper 5 10 14,
  .lower 5 10 14, .upper 5 10 15, .lower 5 10 15, .upper 5 11 12, .lower 5 11 12, .upper 5 11 13, .lower 5 11 13, .upper 5 11 14,
  .lower 5 11 14, .upper 5 11 15, .lower 5 11 15, .upper 5 12 13, .lower 5 12 13, .upper 5 12 14, .lower 5 12 14, .upper 5 12 15,
  .lower 5 12 15, .upper 5 13 14, .lower 5 13 14, .upper 5 13 15, .lower 5 13 15, .upper 5 14 15, .lower 5 14 15, .upper 6 8 9,
  .lower 6 8 9, .upper 6 8 10, .lower 6 8 10, .upper 6 8 11, .lower 6 8 11, .upper 6 8 12, .lower 6 8 12, .upper 6 8 13,
  .lower 6 8 13, .upper 6 8 14, .lower 6 8 14, .upper 6 8 15, .lower 6 8 15, .upper 6 9 10, .lower 6 9 10, .upper 6 9 11,
  .lower 6 9 11, .upper 6 9 12, .lower 6 9 12, .upper 6 9 13, .lower 6 9 13, .upper 6 9 14, .lower 6 9 14, .upper 6 9 15,
  .lower 6 9 15, .upper 6 10 11, .lower 6 10 11, .upper 6 10 12, .lower 6 10 12, .upper 6 10 13, .lower 6 10 13, .upper 6 10 14,
  .lower 6 10 14, .upper 6 10 15, .lower 6 10 15, .upper 6 11 12, .lower 6 11 12, .upper 6 11 13, .lower 6 11 13, .upper 6 11 14,
  .lower 6 11 14, .upper 6 11 15, .lower 6 11 15, .upper 6 12 13, .lower 6 12 13, .upper 6 12 14, .lower 6 12 14, .upper 6 12 15,
  .lower 6 12 15, .upper 6 13 14, .lower 6 13 14, .upper 6 13 15, .lower 6 13 15, .upper 6 14 15, .lower 6 14 15, .upper 7 9 10,
  .lower 7 9 10, .upper 7 9 11, .lower 7 9 11, .upper 7 9 12, .lower 7 9 12, .upper 7 9 13, .lower 7 9 13, .upper 7 9 14,
  .lower 7 9 14, .upper 7 9 15, .lower 7 9 15, .upper 7 10 11, .lower 7 10 11, .upper 7 10 12, .lower 7 10 12, .upper 7 10 13,
  .lower 7 10 13, .upper 7 10 14, .lower 7 10 14, .upper 7 10 15, .lower 7 10 15, .upper 7 11 12, .lower 7 11 12, .upper 7 11 13,
  .lower 7 11 13, .upper 7 11 14, .lower 7 11 14, .upper 7 11 15, .lower 7 11 15, .upper 7 12 13, .lower 7 12 13, .upper 7 12 14,
  .lower 7 12 14, .upper 7 12 15, .lower 7 12 15, .upper 7 13 14, .lower 7 13 14, .upper 7 13 15, .lower 7 13 15, .upper 7 14 15,
  .lower 7 14 15, .upper 8 10 11, .lower 8 10 11, .upper 8 10 12, .lower 8 10 12, .upper 8 10 13, .lower 8 10 13, .upper 8 10 14,
  .lower 8 10 14, .upper 8 10 15, .lower 8 10 15, .upper 8 11 12, .lower 8 11 12, .upper 8 11 13, .lower 8 11 13, .upper 8 11 14,
  .lower 8 11 14, .upper 8 11 15, .lower 8 11 15, .upper 8 12 13, .lower 8 12 13, .upper 8 12 14, .lower 8 12 14, .upper 8 12 15,
  .lower 8 12 15, .upper 8 13 14, .lower 8 13 14, .upper 8 13 15, .lower 8 13 15, .upper 8 14 15, .lower 8 14 15, .upper 9 11 12,
  .lower 9 11 12, .upper 9 11 13, .lower 9 11 13, .upper 9 11 14, .lower 9 11 14, .upper 9 11 15, .lower 9 11 15, .upper 9 12 13,
  .lower 9 12 13, .upper 9 12 14, .lower 9 12 14, .upper 9 12 15, .lower 9 12 15, .upper 9 13 14, .lower 9 13 14, .upper 9 13 15,
  .lower 9 13 15, .upper 9 14 15, .lower 9 14 15, .upper 10 12 13, .lower 10 12 13, .upper 10 12 14, .lower 10 12 14, .upper 10 12 15,
  .lower 10 12 15, .upper 10 13 14, .lower 10 13 14, .upper 10 13 15, .lower 10 13 15, .upper 10 14 15, .lower 10 14 15, .upper 11 13 14,
  .lower 11 13 14, .upper 11 13 15, .lower 11 13 15, .upper 11 14 15, .lower 11 14 15, .upper 12 14 15, .lower 12 14 15, .endpoint 0 3,
  .five 0 3 4, .five 0 3 5, .five 0 3 6, .five 0 3 7, .five 0 3 8, .five 0 3 9, .five 0 3 10, .five 0 3 11,
  .five 0 3 12, .five 0 3 13, .five 0 3 14, .five 0 3 15, .endpoint 0 4, .five 0 4 5, .five 0 4 6, .five 0 4 7,
  .five 0 4 8, .five 0 4 9, .five 0 4 10, .five 0 4 11, .five 0 4 12, .five 0 4 13, .five 0 4 14, .five 0 4 15,
  .endpoint 0 5, .five 0 5 6, .five 0 5 7, .five 0 5 8, .five 0 5 9, .five 0 5 10, .five 0 5 11, .five 0 5 12,
  .five 0 5 13, .five 0 5 14, .five 0 5 15, .endpoint 0 6, .five 0 6 7, .five 0 6 8, .five 0 6 9, .five 0 6 10,
  .five 0 6 11, .five 0 6 12, .five 0 6 13, .five 0 6 14, .five 0 6 15, .endpoint 0 7, .five 0 7 8, .five 0 7 9,
  .five 0 7 10, .five 0 7 11, .five 0 7 12, .five 0 7 13, .five 0 7 14, .five 0 7 15, .endpoint 0 8, .five 0 8 9,
  .five 0 8 10, .five 0 8 11, .five 0 8 12, .five 0 8 13, .five 0 8 14, .five 0 8 15, .endpoint 0 9, .five 0 9 10,
  .five 0 9 11, .five 0 9 12, .five 0 9 13, .five 0 9 14, .five 0 9 15, .endpoint 0 10, .five 0 10 11, .five 0 10 12,
  .five 0 10 13, .five 0 10 14, .five 0 10 15, .endpoint 0 11, .five 0 11 12, .five 0 11 13, .five 0 11 14, .five 0 11 15,
  .endpoint 0 12, .five 0 12 13, .five 0 12 14, .five 0 12 15, .endpoint 0 13, .five 0 13 14, .five 0 13 15, .endpoint 0 14,
  .five 0 14 15, .endpoint 0 15, .endpoint 1 4, .five 1 4 5, .five 1 4 6, .five 1 4 7, .five 1 4 8, .five 1 4 9,
  .five 1 4 10, .five 1 4 11, .five 1 4 12, .five 1 4 13, .five 1 4 14, .five 1 4 15, .endpoint 1 5, .five 1 5 6,
  .five 1 5 7, .five 1 5 8, .five 1 5 9, .five 1 5 10, .five 1 5 11, .five 1 5 12, .five 1 5 13, .five 1 5 14,
  .five 1 5 15, .endpoint 1 6, .five 1 6 7, .five 1 6 8, .five 1 6 9, .five 1 6 10, .five 1 6 11, .five 1 6 12,
  .five 1 6 13, .five 1 6 14, .five 1 6 15, .endpoint 1 7, .five 1 7 8, .five 1 7 9, .five 1 7 10, .five 1 7 11,
  .five 1 7 12, .five 1 7 13, .five 1 7 14, .five 1 7 15, .endpoint 1 8, .five 1 8 9, .five 1 8 10, .five 1 8 11,
  .five 1 8 12, .five 1 8 13, .five 1 8 14, .five 1 8 15, .endpoint 1 9, .five 1 9 10, .five 1 9 11, .five 1 9 12,
  .five 1 9 13, .five 1 9 14, .five 1 9 15, .endpoint 1 10, .five 1 10 11, .five 1 10 12, .five 1 10 13, .five 1 10 14,
  .five 1 10 15, .endpoint 1 11, .five 1 11 12, .five 1 11 13, .five 1 11 14, .five 1 11 15, .endpoint 1 12, .five 1 12 13,
  .five 1 12 14, .five 1 12 15, .endpoint 1 13, .five 1 13 14, .five 1 13 15, .endpoint 1 14, .five 1 14 15, .endpoint 1 15,
  .endpoint 2 5, .five 2 5 6, .five 2 5 7, .five 2 5 8, .five 2 5 9, .five 2 5 10, .five 2 5 11, .five 2 5 12,
  .five 2 5 13, .five 2 5 14, .five 2 5 15, .endpoint 2 6, .five 2 6 7, .five 2 6 8, .five 2 6 9, .five 2 6 10,
  .five 2 6 11, .five 2 6 12, .five 2 6 13, .five 2 6 14, .five 2 6 15, .endpoint 2 7, .five 2 7 8, .five 2 7 9,
  .five 2 7 10, .five 2 7 11, .five 2 7 12, .five 2 7 13, .five 2 7 14, .five 2 7 15, .endpoint 2 8, .five 2 8 9,
  .five 2 8 10, .five 2 8 11, .five 2 8 12, .five 2 8 13, .five 2 8 14, .five 2 8 15, .endpoint 2 9, .five 2 9 10,
  .five 2 9 11, .five 2 9 12, .five 2 9 13, .five 2 9 14, .five 2 9 15, .endpoint 2 10, .five 2 10 11, .five 2 10 12,
  .five 2 10 13, .five 2 10 14, .five 2 10 15, .endpoint 2 11, .five 2 11 12, .five 2 11 13, .five 2 11 14, .five 2 11 15,
  .endpoint 2 12, .five 2 12 13, .five 2 12 14, .five 2 12 15, .endpoint 2 13, .five 2 13 14, .five 2 13 15, .endpoint 2 14,
  .five 2 14 15, .endpoint 2 15, .endpoint 3 6, .five 3 6 7, .five 3 6 8, .five 3 6 9, .five 3 6 10, .five 3 6 11,
  .five 3 6 12, .five 3 6 13, .five 3 6 14, .five 3 6 15, .endpoint 3 7, .five 3 7 8, .five 3 7 9, .five 3 7 10,
  .five 3 7 11, .five 3 7 12, .five 3 7 13, .five 3 7 14, .five 3 7 15, .endpoint 3 8, .five 3 8 9, .five 3 8 10,
  .five 3 8 11, .five 3 8 12, .five 3 8 13, .five 3 8 14, .five 3 8 15, .endpoint 3 9, .five 3 9 10, .five 3 9 11,
  .five 3 9 12, .five 3 9 13, .five 3 9 14, .five 3 9 15, .endpoint 3 10, .five 3 10 11, .five 3 10 12, .five 3 10 13,
  .five 3 10 14, .five 3 10 15, .endpoint 3 11, .five 3 11 12, .five 3 11 13, .five 3 11 14, .five 3 11 15, .endpoint 3 12,
  .five 3 12 13, .five 3 12 14, .five 3 12 15, .endpoint 3 13, .five 3 13 14, .five 3 13 15, .endpoint 3 14, .five 3 14 15,
  .endpoint 3 15, .endpoint 4 7, .five 4 7 8, .five 4 7 9, .five 4 7 10, .five 4 7 11, .five 4 7 12, .five 4 7 13,
  .five 4 7 14, .five 4 7 15, .endpoint 4 8, .five 4 8 9, .five 4 8 10, .five 4 8 11, .five 4 8 12, .five 4 8 13,
  .five 4 8 14, .five 4 8 15, .endpoint 4 9, .five 4 9 10, .five 4 9 11, .five 4 9 12, .five 4 9 13, .five 4 9 14,
  .five 4 9 15, .endpoint 4 10, .five 4 10 11, .five 4 10 12, .five 4 10 13, .five 4 10 14, .five 4 10 15, .endpoint 4 11,
  .five 4 11 12, .five 4 11 13, .five 4 11 14, .five 4 11 15, .endpoint 4 12, .five 4 12 13, .five 4 12 14, .five 4 12 15,
  .endpoint 4 13, .five 4 13 14, .five 4 13 15, .endpoint 4 14, .five 4 14 15, .endpoint 4 15, .endpoint 5 8, .five 5 8 9,
  .five 5 8 10, .five 5 8 11, .five 5 8 12, .five 5 8 13, .five 5 8 14, .five 5 8 15, .endpoint 5 9, .five 5 9 10,
  .five 5 9 11, .five 5 9 12, .five 5 9 13, .five 5 9 14, .five 5 9 15, .endpoint 5 10, .five 5 10 11, .five 5 10 12,
  .five 5 10 13, .five 5 10 14, .five 5 10 15, .endpoint 5 11, .five 5 11 12, .five 5 11 13, .five 5 11 14, .five 5 11 15,
  .endpoint 5 12, .five 5 12 13, .five 5 12 14, .five 5 12 15, .endpoint 5 13, .five 5 13 14, .five 5 13 15, .endpoint 5 14,
  .five 5 14 15, .endpoint 5 15, .endpoint 6 9, .five 6 9 10, .five 6 9 11, .five 6 9 12, .five 6 9 13, .five 6 9 14,
  .five 6 9 15, .endpoint 6 10, .five 6 10 11, .five 6 10 12, .five 6 10 13, .five 6 10 14, .five 6 10 15, .endpoint 6 11,
  .five 6 11 12, .five 6 11 13, .five 6 11 14, .five 6 11 15, .endpoint 6 12, .five 6 12 13, .five 6 12 14, .five 6 12 15,
  .endpoint 6 13, .five 6 13 14, .five 6 13 15, .endpoint 6 14, .five 6 14 15, .endpoint 6 15, .endpoint 7 10, .five 7 10 11,
  .five 7 10 12, .five 7 10 13, .five 7 10 14, .five 7 10 15, .endpoint 7 11, .five 7 11 12, .five 7 11 13, .five 7 11 14,
  .five 7 11 15, .endpoint 7 12, .five 7 12 13, .five 7 12 14, .five 7 12 15, .endpoint 7 13, .five 7 13 14, .five 7 13 15,
  .endpoint 7 14, .five 7 14 15, .endpoint 7 15, .endpoint 8 11, .five 8 11 12, .five 8 11 13, .five 8 11 14, .five 8 11 15,
  .endpoint 8 12, .five 8 12 13, .five 8 12 14, .five 8 12 15, .endpoint 8 13, .five 8 13 14, .five 8 13 15, .endpoint 8 14,
  .five 8 14 15, .endpoint 8 15, .endpoint 9 12, .five 9 12 13, .five 9 12 14, .five 9 12 15, .endpoint 9 13, .five 9 13 14,
  .five 9 13 15, .endpoint 9 14, .five 9 14 15, .endpoint 9 15, .endpoint 10 13, .five 10 13 14, .five 10 13 15, .endpoint 10 14,
  .five 10 14 15, .endpoint 10 15, .endpoint 11 14, .five 11 14 15, .endpoint 11 15, .endpoint 12 15]

private abbrev tabRead (x : Atom) := entries[x.index]?

private def atomBlock0to30 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.unused, .orient 0 1 2, .orient 0 1 3, .orient 0 1 4, .orient 0 1 5, .orient 0 1 6, .orient 0 1 7, .orient 0 1 8, .orient 0 1 9, .orient 0 1 10, .orient 0 1 11, .orient 0 1 12, .orient 0 1 13, .orient 0 1 14, .orient 0 1 15] rfl) (Segment.leaf 15 [.orient 0 2 3, .orient 0 2 4, .orient 0 2 5, .orient 0 2 6, .orient 0 2 7, .orient 0 2 8, .orient 0 2 9, .orient 0 2 10, .orient 0 2 11, .orient 0 2 12, .orient 0 2 13, .orient 0 2 14, .orient 0 2 15, .orient 0 3 4, .orient 0 3 5] rfl) rfl
private def atomBlock30to60 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 0 3 6, .orient 0 3 7, .orient 0 3 8, .orient 0 3 9, .orient 0 3 10, .orient 0 3 11, .orient 0 3 12, .orient 0 3 13, .orient 0 3 14, .orient 0 3 15, .orient 0 4 5, .orient 0 4 6, .orient 0 4 7, .orient 0 4 8, .orient 0 4 9] rfl) (Segment.leaf 15 [.orient 0 4 10, .orient 0 4 11, .orient 0 4 12, .orient 0 4 13, .orient 0 4 14, .orient 0 4 15, .orient 0 5 6, .orient 0 5 7, .orient 0 5 8, .orient 0 5 9, .orient 0 5 10, .orient 0 5 11, .orient 0 5 12, .orient 0 5 13, .orient 0 5 14] rfl) rfl
private def atomBlock0to60 : Segment Atom := Segment.join 60 atomBlock0to30 atomBlock30to60 rfl
private def atomBlock60to90 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 0 5 15, .orient 0 6 7, .orient 0 6 8, .orient 0 6 9, .orient 0 6 10, .orient 0 6 11, .orient 0 6 12, .orient 0 6 13, .orient 0 6 14, .orient 0 6 15, .orient 0 7 8, .orient 0 7 9, .orient 0 7 10, .orient 0 7 11, .orient 0 7 12] rfl) (Segment.leaf 15 [.orient 0 7 13, .orient 0 7 14, .orient 0 7 15, .orient 0 8 9, .orient 0 8 10, .orient 0 8 11, .orient 0 8 12, .orient 0 8 13, .orient 0 8 14, .orient 0 8 15, .orient 0 9 10, .orient 0 9 11, .orient 0 9 12, .orient 0 9 13, .orient 0 9 14] rfl) rfl
private def atomBlock90to120 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 0 9 15, .orient 0 10 11, .orient 0 10 12, .orient 0 10 13, .orient 0 10 14, .orient 0 10 15, .orient 0 11 12, .orient 0 11 13, .orient 0 11 14, .orient 0 11 15, .orient 0 12 13, .orient 0 12 14, .orient 0 12 15, .orient 0 13 14, .orient 0 13 15] rfl) (Segment.leaf 15 [.orient 0 14 15, .orient 1 2 3, .orient 1 2 4, .orient 1 2 5, .orient 1 2 6, .orient 1 2 7, .orient 1 2 8, .orient 1 2 9, .orient 1 2 10, .orient 1 2 11, .orient 1 2 12, .orient 1 2 13, .orient 1 2 14, .orient 1 2 15, .orient 1 3 4] rfl) rfl
private def atomBlock60to120 : Segment Atom := Segment.join 60 atomBlock60to90 atomBlock90to120 rfl
private def atomBlock0to120 : Segment Atom := Segment.join 120 atomBlock0to60 atomBlock60to120 rfl
private def atomBlock120to150 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 1 3 5, .orient 1 3 6, .orient 1 3 7, .orient 1 3 8, .orient 1 3 9, .orient 1 3 10, .orient 1 3 11, .orient 1 3 12, .orient 1 3 13, .orient 1 3 14, .orient 1 3 15, .orient 1 4 5, .orient 1 4 6, .orient 1 4 7, .orient 1 4 8] rfl) (Segment.leaf 15 [.orient 1 4 9, .orient 1 4 10, .orient 1 4 11, .orient 1 4 12, .orient 1 4 13, .orient 1 4 14, .orient 1 4 15, .orient 1 5 6, .orient 1 5 7, .orient 1 5 8, .orient 1 5 9, .orient 1 5 10, .orient 1 5 11, .orient 1 5 12, .orient 1 5 13] rfl) rfl
private def atomBlock150to180 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 1 5 14, .orient 1 5 15, .orient 1 6 7, .orient 1 6 8, .orient 1 6 9, .orient 1 6 10, .orient 1 6 11, .orient 1 6 12, .orient 1 6 13, .orient 1 6 14, .orient 1 6 15, .orient 1 7 8, .orient 1 7 9, .orient 1 7 10, .orient 1 7 11] rfl) (Segment.leaf 15 [.orient 1 7 12, .orient 1 7 13, .orient 1 7 14, .orient 1 7 15, .orient 1 8 9, .orient 1 8 10, .orient 1 8 11, .orient 1 8 12, .orient 1 8 13, .orient 1 8 14, .orient 1 8 15, .orient 1 9 10, .orient 1 9 11, .orient 1 9 12, .orient 1 9 13] rfl) rfl
private def atomBlock120to180 : Segment Atom := Segment.join 60 atomBlock120to150 atomBlock150to180 rfl
private def atomBlock180to210 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 1 9 14, .orient 1 9 15, .orient 1 10 11, .orient 1 10 12, .orient 1 10 13, .orient 1 10 14, .orient 1 10 15, .orient 1 11 12, .orient 1 11 13, .orient 1 11 14, .orient 1 11 15, .orient 1 12 13, .orient 1 12 14, .orient 1 12 15, .orient 1 13 14] rfl) (Segment.leaf 15 [.orient 1 13 15, .orient 1 14 15, .orient 2 3 4, .orient 2 3 5, .orient 2 3 6, .orient 2 3 7, .orient 2 3 8, .orient 2 3 9, .orient 2 3 10, .orient 2 3 11, .orient 2 3 12, .orient 2 3 13, .orient 2 3 14, .orient 2 3 15, .orient 2 4 5] rfl) rfl
private def atomBlock210to240 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 2 4 6, .orient 2 4 7, .orient 2 4 8, .orient 2 4 9, .orient 2 4 10, .orient 2 4 11, .orient 2 4 12, .orient 2 4 13, .orient 2 4 14, .orient 2 4 15, .orient 2 5 6, .orient 2 5 7, .orient 2 5 8, .orient 2 5 9, .orient 2 5 10] rfl) (Segment.leaf 15 [.orient 2 5 11, .orient 2 5 12, .orient 2 5 13, .orient 2 5 14, .orient 2 5 15, .orient 2 6 7, .orient 2 6 8, .orient 2 6 9, .orient 2 6 10, .orient 2 6 11, .orient 2 6 12, .orient 2 6 13, .orient 2 6 14, .orient 2 6 15, .orient 2 7 8] rfl) rfl
private def atomBlock180to240 : Segment Atom := Segment.join 60 atomBlock180to210 atomBlock210to240 rfl
private def atomBlock120to240 : Segment Atom := Segment.join 120 atomBlock120to180 atomBlock180to240 rfl
private def atomBlock0to240 : Segment Atom := Segment.join 240 atomBlock0to120 atomBlock120to240 rfl
private def atomBlock240to270 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 2 7 9, .orient 2 7 10, .orient 2 7 11, .orient 2 7 12, .orient 2 7 13, .orient 2 7 14, .orient 2 7 15, .orient 2 8 9, .orient 2 8 10, .orient 2 8 11, .orient 2 8 12, .orient 2 8 13, .orient 2 8 14, .orient 2 8 15, .orient 2 9 10] rfl) (Segment.leaf 15 [.orient 2 9 11, .orient 2 9 12, .orient 2 9 13, .orient 2 9 14, .orient 2 9 15, .orient 2 10 11, .orient 2 10 12, .orient 2 10 13, .orient 2 10 14, .orient 2 10 15, .orient 2 11 12, .orient 2 11 13, .orient 2 11 14, .orient 2 11 15, .orient 2 12 13] rfl) rfl
private def atomBlock270to300 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 2 12 14, .orient 2 12 15, .orient 2 13 14, .orient 2 13 15, .orient 2 14 15, .orient 3 4 5, .orient 3 4 6, .orient 3 4 7, .orient 3 4 8, .orient 3 4 9, .orient 3 4 10, .orient 3 4 11, .orient 3 4 12, .orient 3 4 13, .orient 3 4 14] rfl) (Segment.leaf 15 [.orient 3 4 15, .orient 3 5 6, .orient 3 5 7, .orient 3 5 8, .orient 3 5 9, .orient 3 5 10, .orient 3 5 11, .orient 3 5 12, .orient 3 5 13, .orient 3 5 14, .orient 3 5 15, .orient 3 6 7, .orient 3 6 8, .orient 3 6 9, .orient 3 6 10] rfl) rfl
private def atomBlock240to300 : Segment Atom := Segment.join 60 atomBlock240to270 atomBlock270to300 rfl
private def atomBlock300to330 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 3 6 11, .orient 3 6 12, .orient 3 6 13, .orient 3 6 14, .orient 3 6 15, .orient 3 7 8, .orient 3 7 9, .orient 3 7 10, .orient 3 7 11, .orient 3 7 12, .orient 3 7 13, .orient 3 7 14, .orient 3 7 15, .orient 3 8 9, .orient 3 8 10] rfl) (Segment.leaf 15 [.orient 3 8 11, .orient 3 8 12, .orient 3 8 13, .orient 3 8 14, .orient 3 8 15, .orient 3 9 10, .orient 3 9 11, .orient 3 9 12, .orient 3 9 13, .orient 3 9 14, .orient 3 9 15, .orient 3 10 11, .orient 3 10 12, .orient 3 10 13, .orient 3 10 14] rfl) rfl
private def atomBlock330to360 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 3 10 15, .orient 3 11 12, .orient 3 11 13, .orient 3 11 14, .orient 3 11 15, .orient 3 12 13, .orient 3 12 14, .orient 3 12 15, .orient 3 13 14, .orient 3 13 15, .orient 3 14 15, .orient 4 5 6, .orient 4 5 7, .orient 4 5 8, .orient 4 5 9] rfl) (Segment.leaf 15 [.orient 4 5 10, .orient 4 5 11, .orient 4 5 12, .orient 4 5 13, .orient 4 5 14, .orient 4 5 15, .orient 4 6 7, .orient 4 6 8, .orient 4 6 9, .orient 4 6 10, .orient 4 6 11, .orient 4 6 12, .orient 4 6 13, .orient 4 6 14, .orient 4 6 15] rfl) rfl
private def atomBlock300to360 : Segment Atom := Segment.join 60 atomBlock300to330 atomBlock330to360 rfl
private def atomBlock240to360 : Segment Atom := Segment.join 120 atomBlock240to300 atomBlock300to360 rfl
private def atomBlock360to390 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 4 7 8, .orient 4 7 9, .orient 4 7 10, .orient 4 7 11, .orient 4 7 12, .orient 4 7 13, .orient 4 7 14, .orient 4 7 15, .orient 4 8 9, .orient 4 8 10, .orient 4 8 11, .orient 4 8 12, .orient 4 8 13, .orient 4 8 14, .orient 4 8 15] rfl) (Segment.leaf 15 [.orient 4 9 10, .orient 4 9 11, .orient 4 9 12, .orient 4 9 13, .orient 4 9 14, .orient 4 9 15, .orient 4 10 11, .orient 4 10 12, .orient 4 10 13, .orient 4 10 14, .orient 4 10 15, .orient 4 11 12, .orient 4 11 13, .orient 4 11 14, .orient 4 11 15] rfl) rfl
private def atomBlock390to420 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 4 12 13, .orient 4 12 14, .orient 4 12 15, .orient 4 13 14, .orient 4 13 15, .orient 4 14 15, .orient 5 6 7, .orient 5 6 8, .orient 5 6 9, .orient 5 6 10, .orient 5 6 11, .orient 5 6 12, .orient 5 6 13, .orient 5 6 14, .orient 5 6 15] rfl) (Segment.leaf 15 [.orient 5 7 8, .orient 5 7 9, .orient 5 7 10, .orient 5 7 11, .orient 5 7 12, .orient 5 7 13, .orient 5 7 14, .orient 5 7 15, .orient 5 8 9, .orient 5 8 10, .orient 5 8 11, .orient 5 8 12, .orient 5 8 13, .orient 5 8 14, .orient 5 8 15] rfl) rfl
private def atomBlock360to420 : Segment Atom := Segment.join 60 atomBlock360to390 atomBlock390to420 rfl
private def atomBlock420to450 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 5 9 10, .orient 5 9 11, .orient 5 9 12, .orient 5 9 13, .orient 5 9 14, .orient 5 9 15, .orient 5 10 11, .orient 5 10 12, .orient 5 10 13, .orient 5 10 14, .orient 5 10 15, .orient 5 11 12, .orient 5 11 13, .orient 5 11 14, .orient 5 11 15] rfl) (Segment.leaf 15 [.orient 5 12 13, .orient 5 12 14, .orient 5 12 15, .orient 5 13 14, .orient 5 13 15, .orient 5 14 15, .orient 6 7 8, .orient 6 7 9, .orient 6 7 10, .orient 6 7 11, .orient 6 7 12, .orient 6 7 13, .orient 6 7 14, .orient 6 7 15, .orient 6 8 9] rfl) rfl
private def atomBlock450to481 : Segment Atom := Segment.join 31 (Segment.leaf 15 [.orient 6 8 10, .orient 6 8 11, .orient 6 8 12, .orient 6 8 13, .orient 6 8 14, .orient 6 8 15, .orient 6 9 10, .orient 6 9 11, .orient 6 9 12, .orient 6 9 13, .orient 6 9 14, .orient 6 9 15, .orient 6 10 11, .orient 6 10 12, .orient 6 10 13] rfl) (Segment.leaf 16 [.orient 6 10 14, .orient 6 10 15, .orient 6 11 12, .orient 6 11 13, .orient 6 11 14, .orient 6 11 15, .orient 6 12 13, .orient 6 12 14, .orient 6 12 15, .orient 6 13 14, .orient 6 13 15, .orient 6 14 15, .orient 7 8 9, .orient 7 8 10, .orient 7 8 11, .orient 7 8 12] rfl) rfl
private def atomBlock420to481 : Segment Atom := Segment.join 61 atomBlock420to450 atomBlock450to481 rfl
private def atomBlock360to481 : Segment Atom := Segment.join 121 atomBlock360to420 atomBlock420to481 rfl
private def atomBlock240to481 : Segment Atom := Segment.join 241 atomBlock240to360 atomBlock360to481 rfl
private def atomBlock0to481 : Segment Atom := Segment.join 481 atomBlock0to240 atomBlock240to481 rfl
private def atomBlock481to511 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 7 8 13, .orient 7 8 14, .orient 7 8 15, .orient 7 9 10, .orient 7 9 11, .orient 7 9 12, .orient 7 9 13, .orient 7 9 14, .orient 7 9 15, .orient 7 10 11, .orient 7 10 12, .orient 7 10 13, .orient 7 10 14, .orient 7 10 15, .orient 7 11 12] rfl) (Segment.leaf 15 [.orient 7 11 13, .orient 7 11 14, .orient 7 11 15, .orient 7 12 13, .orient 7 12 14, .orient 7 12 15, .orient 7 13 14, .orient 7 13 15, .orient 7 14 15, .orient 8 9 10, .orient 8 9 11, .orient 8 9 12, .orient 8 9 13, .orient 8 9 14, .orient 8 9 15] rfl) rfl
private def atomBlock511to541 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 8 10 11, .orient 8 10 12, .orient 8 10 13, .orient 8 10 14, .orient 8 10 15, .orient 8 11 12, .orient 8 11 13, .orient 8 11 14, .orient 8 11 15, .orient 8 12 13, .orient 8 12 14, .orient 8 12 15, .orient 8 13 14, .orient 8 13 15, .orient 8 14 15] rfl) (Segment.leaf 15 [.orient 9 10 11, .orient 9 10 12, .orient 9 10 13, .orient 9 10 14, .orient 9 10 15, .orient 9 11 12, .orient 9 11 13, .orient 9 11 14, .orient 9 11 15, .orient 9 12 13, .orient 9 12 14, .orient 9 12 15, .orient 9 13 14, .orient 9 13 15, .orient 9 14 15] rfl) rfl
private def atomBlock481to541 : Segment Atom := Segment.join 60 atomBlock481to511 atomBlock511to541 rfl
private def atomBlock541to571 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.orient 10 11 12, .orient 10 11 13, .orient 10 11 14, .orient 10 11 15, .orient 10 12 13, .orient 10 12 14, .orient 10 12 15, .orient 10 13 14, .orient 10 13 15, .orient 10 14 15, .orient 11 12 13, .orient 11 12 14, .orient 11 12 15, .orient 11 13 14, .orient 11 13 15] rfl) (Segment.leaf 15 [.orient 11 14 15, .orient 12 13 14, .orient 12 13 15, .orient 12 14 15, .orient 13 14 15, .upper 0 2 3, .lower 0 2 3, .upper 0 2 4, .lower 0 2 4, .upper 0 2 5, .lower 0 2 5, .upper 0 2 6, .lower 0 2 6, .upper 0 2 7, .lower 0 2 7] rfl) rfl
private def atomBlock571to601 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 0 2 8, .lower 0 2 8, .upper 0 2 9, .lower 0 2 9, .upper 0 2 10, .lower 0 2 10, .upper 0 2 11, .lower 0 2 11, .upper 0 2 12, .lower 0 2 12, .upper 0 2 13, .lower 0 2 13, .upper 0 2 14, .lower 0 2 14, .upper 0 2 15] rfl) (Segment.leaf 15 [.lower 0 2 15, .upper 0 3 4, .lower 0 3 4, .upper 0 3 5, .lower 0 3 5, .upper 0 3 6, .lower 0 3 6, .upper 0 3 7, .lower 0 3 7, .upper 0 3 8, .lower 0 3 8, .upper 0 3 9, .lower 0 3 9, .upper 0 3 10, .lower 0 3 10] rfl) rfl
private def atomBlock541to601 : Segment Atom := Segment.join 60 atomBlock541to571 atomBlock571to601 rfl
private def atomBlock481to601 : Segment Atom := Segment.join 120 atomBlock481to541 atomBlock541to601 rfl
private def atomBlock601to631 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 0 3 11, .lower 0 3 11, .upper 0 3 12, .lower 0 3 12, .upper 0 3 13, .lower 0 3 13, .upper 0 3 14, .lower 0 3 14, .upper 0 3 15, .lower 0 3 15, .upper 0 4 5, .lower 0 4 5, .upper 0 4 6, .lower 0 4 6, .upper 0 4 7] rfl) (Segment.leaf 15 [.lower 0 4 7, .upper 0 4 8, .lower 0 4 8, .upper 0 4 9, .lower 0 4 9, .upper 0 4 10, .lower 0 4 10, .upper 0 4 11, .lower 0 4 11, .upper 0 4 12, .lower 0 4 12, .upper 0 4 13, .lower 0 4 13, .upper 0 4 14, .lower 0 4 14] rfl) rfl
private def atomBlock631to661 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 0 4 15, .lower 0 4 15, .upper 0 5 6, .lower 0 5 6, .upper 0 5 7, .lower 0 5 7, .upper 0 5 8, .lower 0 5 8, .upper 0 5 9, .lower 0 5 9, .upper 0 5 10, .lower 0 5 10, .upper 0 5 11, .lower 0 5 11, .upper 0 5 12] rfl) (Segment.leaf 15 [.lower 0 5 12, .upper 0 5 13, .lower 0 5 13, .upper 0 5 14, .lower 0 5 14, .upper 0 5 15, .lower 0 5 15, .upper 0 6 7, .lower 0 6 7, .upper 0 6 8, .lower 0 6 8, .upper 0 6 9, .lower 0 6 9, .upper 0 6 10, .lower 0 6 10] rfl) rfl
private def atomBlock601to661 : Segment Atom := Segment.join 60 atomBlock601to631 atomBlock631to661 rfl
private def atomBlock661to691 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 0 6 11, .lower 0 6 11, .upper 0 6 12, .lower 0 6 12, .upper 0 6 13, .lower 0 6 13, .upper 0 6 14, .lower 0 6 14, .upper 0 6 15, .lower 0 6 15, .upper 0 7 8, .lower 0 7 8, .upper 0 7 9, .lower 0 7 9, .upper 0 7 10] rfl) (Segment.leaf 15 [.lower 0 7 10, .upper 0 7 11, .lower 0 7 11, .upper 0 7 12, .lower 0 7 12, .upper 0 7 13, .lower 0 7 13, .upper 0 7 14, .lower 0 7 14, .upper 0 7 15, .lower 0 7 15, .upper 0 8 9, .lower 0 8 9, .upper 0 8 10, .lower 0 8 10] rfl) rfl
private def atomBlock691to722 : Segment Atom := Segment.join 31 (Segment.leaf 15 [.upper 0 8 11, .lower 0 8 11, .upper 0 8 12, .lower 0 8 12, .upper 0 8 13, .lower 0 8 13, .upper 0 8 14, .lower 0 8 14, .upper 0 8 15, .lower 0 8 15, .upper 0 9 10, .lower 0 9 10, .upper 0 9 11, .lower 0 9 11, .upper 0 9 12] rfl) (Segment.leaf 16 [.lower 0 9 12, .upper 0 9 13, .lower 0 9 13, .upper 0 9 14, .lower 0 9 14, .upper 0 9 15, .lower 0 9 15, .upper 0 10 11, .lower 0 10 11, .upper 0 10 12, .lower 0 10 12, .upper 0 10 13, .lower 0 10 13, .upper 0 10 14, .lower 0 10 14, .upper 0 10 15] rfl) rfl
private def atomBlock661to722 : Segment Atom := Segment.join 61 atomBlock661to691 atomBlock691to722 rfl
private def atomBlock601to722 : Segment Atom := Segment.join 121 atomBlock601to661 atomBlock661to722 rfl
private def atomBlock481to722 : Segment Atom := Segment.join 241 atomBlock481to601 atomBlock601to722 rfl
private def atomBlock722to752 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.lower 0 10 15, .upper 0 11 12, .lower 0 11 12, .upper 0 11 13, .lower 0 11 13, .upper 0 11 14, .lower 0 11 14, .upper 0 11 15, .lower 0 11 15, .upper 0 12 13, .lower 0 12 13, .upper 0 12 14, .lower 0 12 14, .upper 0 12 15, .lower 0 12 15] rfl) (Segment.leaf 15 [.upper 0 13 14, .lower 0 13 14, .upper 0 13 15, .lower 0 13 15, .upper 0 14 15, .lower 0 14 15, .upper 1 3 4, .lower 1 3 4, .upper 1 3 5, .lower 1 3 5, .upper 1 3 6, .lower 1 3 6, .upper 1 3 7, .lower 1 3 7, .upper 1 3 8] rfl) rfl
private def atomBlock752to782 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.lower 1 3 8, .upper 1 3 9, .lower 1 3 9, .upper 1 3 10, .lower 1 3 10, .upper 1 3 11, .lower 1 3 11, .upper 1 3 12, .lower 1 3 12, .upper 1 3 13, .lower 1 3 13, .upper 1 3 14, .lower 1 3 14, .upper 1 3 15, .lower 1 3 15] rfl) (Segment.leaf 15 [.upper 1 4 5, .lower 1 4 5, .upper 1 4 6, .lower 1 4 6, .upper 1 4 7, .lower 1 4 7, .upper 1 4 8, .lower 1 4 8, .upper 1 4 9, .lower 1 4 9, .upper 1 4 10, .lower 1 4 10, .upper 1 4 11, .lower 1 4 11, .upper 1 4 12] rfl) rfl
private def atomBlock722to782 : Segment Atom := Segment.join 60 atomBlock722to752 atomBlock752to782 rfl
private def atomBlock782to812 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.lower 1 4 12, .upper 1 4 13, .lower 1 4 13, .upper 1 4 14, .lower 1 4 14, .upper 1 4 15, .lower 1 4 15, .upper 1 5 6, .lower 1 5 6, .upper 1 5 7, .lower 1 5 7, .upper 1 5 8, .lower 1 5 8, .upper 1 5 9, .lower 1 5 9] rfl) (Segment.leaf 15 [.upper 1 5 10, .lower 1 5 10, .upper 1 5 11, .lower 1 5 11, .upper 1 5 12, .lower 1 5 12, .upper 1 5 13, .lower 1 5 13, .upper 1 5 14, .lower 1 5 14, .upper 1 5 15, .lower 1 5 15, .upper 1 6 7, .lower 1 6 7, .upper 1 6 8] rfl) rfl
private def atomBlock812to842 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.lower 1 6 8, .upper 1 6 9, .lower 1 6 9, .upper 1 6 10, .lower 1 6 10, .upper 1 6 11, .lower 1 6 11, .upper 1 6 12, .lower 1 6 12, .upper 1 6 13, .lower 1 6 13, .upper 1 6 14, .lower 1 6 14, .upper 1 6 15, .lower 1 6 15] rfl) (Segment.leaf 15 [.upper 1 7 8, .lower 1 7 8, .upper 1 7 9, .lower 1 7 9, .upper 1 7 10, .lower 1 7 10, .upper 1 7 11, .lower 1 7 11, .upper 1 7 12, .lower 1 7 12, .upper 1 7 13, .lower 1 7 13, .upper 1 7 14, .lower 1 7 14, .upper 1 7 15] rfl) rfl
private def atomBlock782to842 : Segment Atom := Segment.join 60 atomBlock782to812 atomBlock812to842 rfl
private def atomBlock722to842 : Segment Atom := Segment.join 120 atomBlock722to782 atomBlock782to842 rfl
private def atomBlock842to872 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.lower 1 7 15, .upper 1 8 9, .lower 1 8 9, .upper 1 8 10, .lower 1 8 10, .upper 1 8 11, .lower 1 8 11, .upper 1 8 12, .lower 1 8 12, .upper 1 8 13, .lower 1 8 13, .upper 1 8 14, .lower 1 8 14, .upper 1 8 15, .lower 1 8 15] rfl) (Segment.leaf 15 [.upper 1 9 10, .lower 1 9 10, .upper 1 9 11, .lower 1 9 11, .upper 1 9 12, .lower 1 9 12, .upper 1 9 13, .lower 1 9 13, .upper 1 9 14, .lower 1 9 14, .upper 1 9 15, .lower 1 9 15, .upper 1 10 11, .lower 1 10 11, .upper 1 10 12] rfl) rfl
private def atomBlock872to902 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.lower 1 10 12, .upper 1 10 13, .lower 1 10 13, .upper 1 10 14, .lower 1 10 14, .upper 1 10 15, .lower 1 10 15, .upper 1 11 12, .lower 1 11 12, .upper 1 11 13, .lower 1 11 13, .upper 1 11 14, .lower 1 11 14, .upper 1 11 15, .lower 1 11 15] rfl) (Segment.leaf 15 [.upper 1 12 13, .lower 1 12 13, .upper 1 12 14, .lower 1 12 14, .upper 1 12 15, .lower 1 12 15, .upper 1 13 14, .lower 1 13 14, .upper 1 13 15, .lower 1 13 15, .upper 1 14 15, .lower 1 14 15, .upper 2 4 5, .lower 2 4 5, .upper 2 4 6] rfl) rfl
private def atomBlock842to902 : Segment Atom := Segment.join 60 atomBlock842to872 atomBlock872to902 rfl
private def atomBlock902to932 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.lower 2 4 6, .upper 2 4 7, .lower 2 4 7, .upper 2 4 8, .lower 2 4 8, .upper 2 4 9, .lower 2 4 9, .upper 2 4 10, .lower 2 4 10, .upper 2 4 11, .lower 2 4 11, .upper 2 4 12, .lower 2 4 12, .upper 2 4 13, .lower 2 4 13] rfl) (Segment.leaf 15 [.upper 2 4 14, .lower 2 4 14, .upper 2 4 15, .lower 2 4 15, .upper 2 5 6, .lower 2 5 6, .upper 2 5 7, .lower 2 5 7, .upper 2 5 8, .lower 2 5 8, .upper 2 5 9, .lower 2 5 9, .upper 2 5 10, .lower 2 5 10, .upper 2 5 11] rfl) rfl
private def atomBlock932to963 : Segment Atom := Segment.join 31 (Segment.leaf 15 [.lower 2 5 11, .upper 2 5 12, .lower 2 5 12, .upper 2 5 13, .lower 2 5 13, .upper 2 5 14, .lower 2 5 14, .upper 2 5 15, .lower 2 5 15, .upper 2 6 7, .lower 2 6 7, .upper 2 6 8, .lower 2 6 8, .upper 2 6 9, .lower 2 6 9] rfl) (Segment.leaf 16 [.upper 2 6 10, .lower 2 6 10, .upper 2 6 11, .lower 2 6 11, .upper 2 6 12, .lower 2 6 12, .upper 2 6 13, .lower 2 6 13, .upper 2 6 14, .lower 2 6 14, .upper 2 6 15, .lower 2 6 15, .upper 2 7 8, .lower 2 7 8, .upper 2 7 9, .lower 2 7 9] rfl) rfl
private def atomBlock902to963 : Segment Atom := Segment.join 61 atomBlock902to932 atomBlock932to963 rfl
private def atomBlock842to963 : Segment Atom := Segment.join 121 atomBlock842to902 atomBlock902to963 rfl
private def atomBlock722to963 : Segment Atom := Segment.join 241 atomBlock722to842 atomBlock842to963 rfl
private def atomBlock481to963 : Segment Atom := Segment.join 482 atomBlock481to722 atomBlock722to963 rfl
private def atomBlock0to963 : Segment Atom := Segment.join 963 atomBlock0to481 atomBlock481to963 rfl
private def atomBlock963to993 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 2 7 10, .lower 2 7 10, .upper 2 7 11, .lower 2 7 11, .upper 2 7 12, .lower 2 7 12, .upper 2 7 13, .lower 2 7 13, .upper 2 7 14, .lower 2 7 14, .upper 2 7 15, .lower 2 7 15, .upper 2 8 9, .lower 2 8 9, .upper 2 8 10] rfl) (Segment.leaf 15 [.lower 2 8 10, .upper 2 8 11, .lower 2 8 11, .upper 2 8 12, .lower 2 8 12, .upper 2 8 13, .lower 2 8 13, .upper 2 8 14, .lower 2 8 14, .upper 2 8 15, .lower 2 8 15, .upper 2 9 10, .lower 2 9 10, .upper 2 9 11, .lower 2 9 11] rfl) rfl
private def atomBlock993to1023 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 2 9 12, .lower 2 9 12, .upper 2 9 13, .lower 2 9 13, .upper 2 9 14, .lower 2 9 14, .upper 2 9 15, .lower 2 9 15, .upper 2 10 11, .lower 2 10 11, .upper 2 10 12, .lower 2 10 12, .upper 2 10 13, .lower 2 10 13, .upper 2 10 14] rfl) (Segment.leaf 15 [.lower 2 10 14, .upper 2 10 15, .lower 2 10 15, .upper 2 11 12, .lower 2 11 12, .upper 2 11 13, .lower 2 11 13, .upper 2 11 14, .lower 2 11 14, .upper 2 11 15, .lower 2 11 15, .upper 2 12 13, .lower 2 12 13, .upper 2 12 14, .lower 2 12 14] rfl) rfl
private def atomBlock963to1023 : Segment Atom := Segment.join 60 atomBlock963to993 atomBlock993to1023 rfl
private def atomBlock1023to1053 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 2 12 15, .lower 2 12 15, .upper 2 13 14, .lower 2 13 14, .upper 2 13 15, .lower 2 13 15, .upper 2 14 15, .lower 2 14 15, .upper 3 5 6, .lower 3 5 6, .upper 3 5 7, .lower 3 5 7, .upper 3 5 8, .lower 3 5 8, .upper 3 5 9] rfl) (Segment.leaf 15 [.lower 3 5 9, .upper 3 5 10, .lower 3 5 10, .upper 3 5 11, .lower 3 5 11, .upper 3 5 12, .lower 3 5 12, .upper 3 5 13, .lower 3 5 13, .upper 3 5 14, .lower 3 5 14, .upper 3 5 15, .lower 3 5 15, .upper 3 6 7, .lower 3 6 7] rfl) rfl
private def atomBlock1053to1083 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 3 6 8, .lower 3 6 8, .upper 3 6 9, .lower 3 6 9, .upper 3 6 10, .lower 3 6 10, .upper 3 6 11, .lower 3 6 11, .upper 3 6 12, .lower 3 6 12, .upper 3 6 13, .lower 3 6 13, .upper 3 6 14, .lower 3 6 14, .upper 3 6 15] rfl) (Segment.leaf 15 [.lower 3 6 15, .upper 3 7 8, .lower 3 7 8, .upper 3 7 9, .lower 3 7 9, .upper 3 7 10, .lower 3 7 10, .upper 3 7 11, .lower 3 7 11, .upper 3 7 12, .lower 3 7 12, .upper 3 7 13, .lower 3 7 13, .upper 3 7 14, .lower 3 7 14] rfl) rfl
private def atomBlock1023to1083 : Segment Atom := Segment.join 60 atomBlock1023to1053 atomBlock1053to1083 rfl
private def atomBlock963to1083 : Segment Atom := Segment.join 120 atomBlock963to1023 atomBlock1023to1083 rfl
private def atomBlock1083to1113 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 3 7 15, .lower 3 7 15, .upper 3 8 9, .lower 3 8 9, .upper 3 8 10, .lower 3 8 10, .upper 3 8 11, .lower 3 8 11, .upper 3 8 12, .lower 3 8 12, .upper 3 8 13, .lower 3 8 13, .upper 3 8 14, .lower 3 8 14, .upper 3 8 15] rfl) (Segment.leaf 15 [.lower 3 8 15, .upper 3 9 10, .lower 3 9 10, .upper 3 9 11, .lower 3 9 11, .upper 3 9 12, .lower 3 9 12, .upper 3 9 13, .lower 3 9 13, .upper 3 9 14, .lower 3 9 14, .upper 3 9 15, .lower 3 9 15, .upper 3 10 11, .lower 3 10 11] rfl) rfl
private def atomBlock1113to1143 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 3 10 12, .lower 3 10 12, .upper 3 10 13, .lower 3 10 13, .upper 3 10 14, .lower 3 10 14, .upper 3 10 15, .lower 3 10 15, .upper 3 11 12, .lower 3 11 12, .upper 3 11 13, .lower 3 11 13, .upper 3 11 14, .lower 3 11 14, .upper 3 11 15] rfl) (Segment.leaf 15 [.lower 3 11 15, .upper 3 12 13, .lower 3 12 13, .upper 3 12 14, .lower 3 12 14, .upper 3 12 15, .lower 3 12 15, .upper 3 13 14, .lower 3 13 14, .upper 3 13 15, .lower 3 13 15, .upper 3 14 15, .lower 3 14 15, .upper 4 6 7, .lower 4 6 7] rfl) rfl
private def atomBlock1083to1143 : Segment Atom := Segment.join 60 atomBlock1083to1113 atomBlock1113to1143 rfl
private def atomBlock1143to1173 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 4 6 8, .lower 4 6 8, .upper 4 6 9, .lower 4 6 9, .upper 4 6 10, .lower 4 6 10, .upper 4 6 11, .lower 4 6 11, .upper 4 6 12, .lower 4 6 12, .upper 4 6 13, .lower 4 6 13, .upper 4 6 14, .lower 4 6 14, .upper 4 6 15] rfl) (Segment.leaf 15 [.lower 4 6 15, .upper 4 7 8, .lower 4 7 8, .upper 4 7 9, .lower 4 7 9, .upper 4 7 10, .lower 4 7 10, .upper 4 7 11, .lower 4 7 11, .upper 4 7 12, .lower 4 7 12, .upper 4 7 13, .lower 4 7 13, .upper 4 7 14, .lower 4 7 14] rfl) rfl
private def atomBlock1173to1203 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 4 7 15, .lower 4 7 15, .upper 4 8 9, .lower 4 8 9, .upper 4 8 10, .lower 4 8 10, .upper 4 8 11, .lower 4 8 11, .upper 4 8 12, .lower 4 8 12, .upper 4 8 13, .lower 4 8 13, .upper 4 8 14, .lower 4 8 14, .upper 4 8 15] rfl) (Segment.leaf 15 [.lower 4 8 15, .upper 4 9 10, .lower 4 9 10, .upper 4 9 11, .lower 4 9 11, .upper 4 9 12, .lower 4 9 12, .upper 4 9 13, .lower 4 9 13, .upper 4 9 14, .lower 4 9 14, .upper 4 9 15, .lower 4 9 15, .upper 4 10 11, .lower 4 10 11] rfl) rfl
private def atomBlock1143to1203 : Segment Atom := Segment.join 60 atomBlock1143to1173 atomBlock1173to1203 rfl
private def atomBlock1083to1203 : Segment Atom := Segment.join 120 atomBlock1083to1143 atomBlock1143to1203 rfl
private def atomBlock963to1203 : Segment Atom := Segment.join 240 atomBlock963to1083 atomBlock1083to1203 rfl
private def atomBlock1203to1233 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 4 10 12, .lower 4 10 12, .upper 4 10 13, .lower 4 10 13, .upper 4 10 14, .lower 4 10 14, .upper 4 10 15, .lower 4 10 15, .upper 4 11 12, .lower 4 11 12, .upper 4 11 13, .lower 4 11 13, .upper 4 11 14, .lower 4 11 14, .upper 4 11 15] rfl) (Segment.leaf 15 [.lower 4 11 15, .upper 4 12 13, .lower 4 12 13, .upper 4 12 14, .lower 4 12 14, .upper 4 12 15, .lower 4 12 15, .upper 4 13 14, .lower 4 13 14, .upper 4 13 15, .lower 4 13 15, .upper 4 14 15, .lower 4 14 15, .upper 5 7 8, .lower 5 7 8] rfl) rfl
private def atomBlock1233to1263 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 5 7 9, .lower 5 7 9, .upper 5 7 10, .lower 5 7 10, .upper 5 7 11, .lower 5 7 11, .upper 5 7 12, .lower 5 7 12, .upper 5 7 13, .lower 5 7 13, .upper 5 7 14, .lower 5 7 14, .upper 5 7 15, .lower 5 7 15, .upper 5 8 9] rfl) (Segment.leaf 15 [.lower 5 8 9, .upper 5 8 10, .lower 5 8 10, .upper 5 8 11, .lower 5 8 11, .upper 5 8 12, .lower 5 8 12, .upper 5 8 13, .lower 5 8 13, .upper 5 8 14, .lower 5 8 14, .upper 5 8 15, .lower 5 8 15, .upper 5 9 10, .lower 5 9 10] rfl) rfl
private def atomBlock1203to1263 : Segment Atom := Segment.join 60 atomBlock1203to1233 atomBlock1233to1263 rfl
private def atomBlock1263to1293 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 5 9 11, .lower 5 9 11, .upper 5 9 12, .lower 5 9 12, .upper 5 9 13, .lower 5 9 13, .upper 5 9 14, .lower 5 9 14, .upper 5 9 15, .lower 5 9 15, .upper 5 10 11, .lower 5 10 11, .upper 5 10 12, .lower 5 10 12, .upper 5 10 13] rfl) (Segment.leaf 15 [.lower 5 10 13, .upper 5 10 14, .lower 5 10 14, .upper 5 10 15, .lower 5 10 15, .upper 5 11 12, .lower 5 11 12, .upper 5 11 13, .lower 5 11 13, .upper 5 11 14, .lower 5 11 14, .upper 5 11 15, .lower 5 11 15, .upper 5 12 13, .lower 5 12 13] rfl) rfl
private def atomBlock1293to1323 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 5 12 14, .lower 5 12 14, .upper 5 12 15, .lower 5 12 15, .upper 5 13 14, .lower 5 13 14, .upper 5 13 15, .lower 5 13 15, .upper 5 14 15, .lower 5 14 15, .upper 6 8 9, .lower 6 8 9, .upper 6 8 10, .lower 6 8 10, .upper 6 8 11] rfl) (Segment.leaf 15 [.lower 6 8 11, .upper 6 8 12, .lower 6 8 12, .upper 6 8 13, .lower 6 8 13, .upper 6 8 14, .lower 6 8 14, .upper 6 8 15, .lower 6 8 15, .upper 6 9 10, .lower 6 9 10, .upper 6 9 11, .lower 6 9 11, .upper 6 9 12, .lower 6 9 12] rfl) rfl
private def atomBlock1263to1323 : Segment Atom := Segment.join 60 atomBlock1263to1293 atomBlock1293to1323 rfl
private def atomBlock1203to1323 : Segment Atom := Segment.join 120 atomBlock1203to1263 atomBlock1263to1323 rfl
private def atomBlock1323to1353 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 6 9 13, .lower 6 9 13, .upper 6 9 14, .lower 6 9 14, .upper 6 9 15, .lower 6 9 15, .upper 6 10 11, .lower 6 10 11, .upper 6 10 12, .lower 6 10 12, .upper 6 10 13, .lower 6 10 13, .upper 6 10 14, .lower 6 10 14, .upper 6 10 15] rfl) (Segment.leaf 15 [.lower 6 10 15, .upper 6 11 12, .lower 6 11 12, .upper 6 11 13, .lower 6 11 13, .upper 6 11 14, .lower 6 11 14, .upper 6 11 15, .lower 6 11 15, .upper 6 12 13, .lower 6 12 13, .upper 6 12 14, .lower 6 12 14, .upper 6 12 15, .lower 6 12 15] rfl) rfl
private def atomBlock1353to1383 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 6 13 14, .lower 6 13 14, .upper 6 13 15, .lower 6 13 15, .upper 6 14 15, .lower 6 14 15, .upper 7 9 10, .lower 7 9 10, .upper 7 9 11, .lower 7 9 11, .upper 7 9 12, .lower 7 9 12, .upper 7 9 13, .lower 7 9 13, .upper 7 9 14] rfl) (Segment.leaf 15 [.lower 7 9 14, .upper 7 9 15, .lower 7 9 15, .upper 7 10 11, .lower 7 10 11, .upper 7 10 12, .lower 7 10 12, .upper 7 10 13, .lower 7 10 13, .upper 7 10 14, .lower 7 10 14, .upper 7 10 15, .lower 7 10 15, .upper 7 11 12, .lower 7 11 12] rfl) rfl
private def atomBlock1323to1383 : Segment Atom := Segment.join 60 atomBlock1323to1353 atomBlock1353to1383 rfl
private def atomBlock1383to1413 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.upper 7 11 13, .lower 7 11 13, .upper 7 11 14, .lower 7 11 14, .upper 7 11 15, .lower 7 11 15, .upper 7 12 13, .lower 7 12 13, .upper 7 12 14, .lower 7 12 14, .upper 7 12 15, .lower 7 12 15, .upper 7 13 14, .lower 7 13 14, .upper 7 13 15] rfl) (Segment.leaf 15 [.lower 7 13 15, .upper 7 14 15, .lower 7 14 15, .upper 8 10 11, .lower 8 10 11, .upper 8 10 12, .lower 8 10 12, .upper 8 10 13, .lower 8 10 13, .upper 8 10 14, .lower 8 10 14, .upper 8 10 15, .lower 8 10 15, .upper 8 11 12, .lower 8 11 12] rfl) rfl
private def atomBlock1413to1444 : Segment Atom := Segment.join 31 (Segment.leaf 15 [.upper 8 11 13, .lower 8 11 13, .upper 8 11 14, .lower 8 11 14, .upper 8 11 15, .lower 8 11 15, .upper 8 12 13, .lower 8 12 13, .upper 8 12 14, .lower 8 12 14, .upper 8 12 15, .lower 8 12 15, .upper 8 13 14, .lower 8 13 14, .upper 8 13 15] rfl) (Segment.leaf 16 [.lower 8 13 15, .upper 8 14 15, .lower 8 14 15, .upper 9 11 12, .lower 9 11 12, .upper 9 11 13, .lower 9 11 13, .upper 9 11 14, .lower 9 11 14, .upper 9 11 15, .lower 9 11 15, .upper 9 12 13, .lower 9 12 13, .upper 9 12 14, .lower 9 12 14, .upper 9 12 15] rfl) rfl
private def atomBlock1383to1444 : Segment Atom := Segment.join 61 atomBlock1383to1413 atomBlock1413to1444 rfl
private def atomBlock1323to1444 : Segment Atom := Segment.join 121 atomBlock1323to1383 atomBlock1383to1444 rfl
private def atomBlock1203to1444 : Segment Atom := Segment.join 241 atomBlock1203to1323 atomBlock1323to1444 rfl
private def atomBlock963to1444 : Segment Atom := Segment.join 481 atomBlock963to1203 atomBlock1203to1444 rfl
private def atomBlock1444to1474 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.lower 9 12 15, .upper 9 13 14, .lower 9 13 14, .upper 9 13 15, .lower 9 13 15, .upper 9 14 15, .lower 9 14 15, .upper 10 12 13, .lower 10 12 13, .upper 10 12 14, .lower 10 12 14, .upper 10 12 15, .lower 10 12 15, .upper 10 13 14, .lower 10 13 14] rfl) (Segment.leaf 15 [.upper 10 13 15, .lower 10 13 15, .upper 10 14 15, .lower 10 14 15, .upper 11 13 14, .lower 11 13 14, .upper 11 13 15, .lower 11 13 15, .upper 11 14 15, .lower 11 14 15, .upper 12 14 15, .lower 12 14 15, .endpoint 0 3, .five 0 3 4, .five 0 3 5] rfl) rfl
private def atomBlock1474to1504 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.five 0 3 6, .five 0 3 7, .five 0 3 8, .five 0 3 9, .five 0 3 10, .five 0 3 11, .five 0 3 12, .five 0 3 13, .five 0 3 14, .five 0 3 15, .endpoint 0 4, .five 0 4 5, .five 0 4 6, .five 0 4 7, .five 0 4 8] rfl) (Segment.leaf 15 [.five 0 4 9, .five 0 4 10, .five 0 4 11, .five 0 4 12, .five 0 4 13, .five 0 4 14, .five 0 4 15, .endpoint 0 5, .five 0 5 6, .five 0 5 7, .five 0 5 8, .five 0 5 9, .five 0 5 10, .five 0 5 11, .five 0 5 12] rfl) rfl
private def atomBlock1444to1504 : Segment Atom := Segment.join 60 atomBlock1444to1474 atomBlock1474to1504 rfl
private def atomBlock1504to1534 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.five 0 5 13, .five 0 5 14, .five 0 5 15, .endpoint 0 6, .five 0 6 7, .five 0 6 8, .five 0 6 9, .five 0 6 10, .five 0 6 11, .five 0 6 12, .five 0 6 13, .five 0 6 14, .five 0 6 15, .endpoint 0 7, .five 0 7 8] rfl) (Segment.leaf 15 [.five 0 7 9, .five 0 7 10, .five 0 7 11, .five 0 7 12, .five 0 7 13, .five 0 7 14, .five 0 7 15, .endpoint 0 8, .five 0 8 9, .five 0 8 10, .five 0 8 11, .five 0 8 12, .five 0 8 13, .five 0 8 14, .five 0 8 15] rfl) rfl
private def atomBlock1534to1564 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.endpoint 0 9, .five 0 9 10, .five 0 9 11, .five 0 9 12, .five 0 9 13, .five 0 9 14, .five 0 9 15, .endpoint 0 10, .five 0 10 11, .five 0 10 12, .five 0 10 13, .five 0 10 14, .five 0 10 15, .endpoint 0 11, .five 0 11 12] rfl) (Segment.leaf 15 [.five 0 11 13, .five 0 11 14, .five 0 11 15, .endpoint 0 12, .five 0 12 13, .five 0 12 14, .five 0 12 15, .endpoint 0 13, .five 0 13 14, .five 0 13 15, .endpoint 0 14, .five 0 14 15, .endpoint 0 15, .endpoint 1 4, .five 1 4 5] rfl) rfl
private def atomBlock1504to1564 : Segment Atom := Segment.join 60 atomBlock1504to1534 atomBlock1534to1564 rfl
private def atomBlock1444to1564 : Segment Atom := Segment.join 120 atomBlock1444to1504 atomBlock1504to1564 rfl
private def atomBlock1564to1594 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.five 1 4 6, .five 1 4 7, .five 1 4 8, .five 1 4 9, .five 1 4 10, .five 1 4 11, .five 1 4 12, .five 1 4 13, .five 1 4 14, .five 1 4 15, .endpoint 1 5, .five 1 5 6, .five 1 5 7, .five 1 5 8, .five 1 5 9] rfl) (Segment.leaf 15 [.five 1 5 10, .five 1 5 11, .five 1 5 12, .five 1 5 13, .five 1 5 14, .five 1 5 15, .endpoint 1 6, .five 1 6 7, .five 1 6 8, .five 1 6 9, .five 1 6 10, .five 1 6 11, .five 1 6 12, .five 1 6 13, .five 1 6 14] rfl) rfl
private def atomBlock1594to1624 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.five 1 6 15, .endpoint 1 7, .five 1 7 8, .five 1 7 9, .five 1 7 10, .five 1 7 11, .five 1 7 12, .five 1 7 13, .five 1 7 14, .five 1 7 15, .endpoint 1 8, .five 1 8 9, .five 1 8 10, .five 1 8 11, .five 1 8 12] rfl) (Segment.leaf 15 [.five 1 8 13, .five 1 8 14, .five 1 8 15, .endpoint 1 9, .five 1 9 10, .five 1 9 11, .five 1 9 12, .five 1 9 13, .five 1 9 14, .five 1 9 15, .endpoint 1 10, .five 1 10 11, .five 1 10 12, .five 1 10 13, .five 1 10 14] rfl) rfl
private def atomBlock1564to1624 : Segment Atom := Segment.join 60 atomBlock1564to1594 atomBlock1594to1624 rfl
private def atomBlock1624to1654 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.five 1 10 15, .endpoint 1 11, .five 1 11 12, .five 1 11 13, .five 1 11 14, .five 1 11 15, .endpoint 1 12, .five 1 12 13, .five 1 12 14, .five 1 12 15, .endpoint 1 13, .five 1 13 14, .five 1 13 15, .endpoint 1 14, .five 1 14 15] rfl) (Segment.leaf 15 [.endpoint 1 15, .endpoint 2 5, .five 2 5 6, .five 2 5 7, .five 2 5 8, .five 2 5 9, .five 2 5 10, .five 2 5 11, .five 2 5 12, .five 2 5 13, .five 2 5 14, .five 2 5 15, .endpoint 2 6, .five 2 6 7, .five 2 6 8] rfl) rfl
private def atomBlock1654to1685 : Segment Atom := Segment.join 31 (Segment.leaf 15 [.five 2 6 9, .five 2 6 10, .five 2 6 11, .five 2 6 12, .five 2 6 13, .five 2 6 14, .five 2 6 15, .endpoint 2 7, .five 2 7 8, .five 2 7 9, .five 2 7 10, .five 2 7 11, .five 2 7 12, .five 2 7 13, .five 2 7 14] rfl) (Segment.leaf 16 [.five 2 7 15, .endpoint 2 8, .five 2 8 9, .five 2 8 10, .five 2 8 11, .five 2 8 12, .five 2 8 13, .five 2 8 14, .five 2 8 15, .endpoint 2 9, .five 2 9 10, .five 2 9 11, .five 2 9 12, .five 2 9 13, .five 2 9 14, .five 2 9 15] rfl) rfl
private def atomBlock1624to1685 : Segment Atom := Segment.join 61 atomBlock1624to1654 atomBlock1654to1685 rfl
private def atomBlock1564to1685 : Segment Atom := Segment.join 121 atomBlock1564to1624 atomBlock1624to1685 rfl
private def atomBlock1444to1685 : Segment Atom := Segment.join 241 atomBlock1444to1564 atomBlock1564to1685 rfl
private def atomBlock1685to1715 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.endpoint 2 10, .five 2 10 11, .five 2 10 12, .five 2 10 13, .five 2 10 14, .five 2 10 15, .endpoint 2 11, .five 2 11 12, .five 2 11 13, .five 2 11 14, .five 2 11 15, .endpoint 2 12, .five 2 12 13, .five 2 12 14, .five 2 12 15] rfl) (Segment.leaf 15 [.endpoint 2 13, .five 2 13 14, .five 2 13 15, .endpoint 2 14, .five 2 14 15, .endpoint 2 15, .endpoint 3 6, .five 3 6 7, .five 3 6 8, .five 3 6 9, .five 3 6 10, .five 3 6 11, .five 3 6 12, .five 3 6 13, .five 3 6 14] rfl) rfl
private def atomBlock1715to1745 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.five 3 6 15, .endpoint 3 7, .five 3 7 8, .five 3 7 9, .five 3 7 10, .five 3 7 11, .five 3 7 12, .five 3 7 13, .five 3 7 14, .five 3 7 15, .endpoint 3 8, .five 3 8 9, .five 3 8 10, .five 3 8 11, .five 3 8 12] rfl) (Segment.leaf 15 [.five 3 8 13, .five 3 8 14, .five 3 8 15, .endpoint 3 9, .five 3 9 10, .five 3 9 11, .five 3 9 12, .five 3 9 13, .five 3 9 14, .five 3 9 15, .endpoint 3 10, .five 3 10 11, .five 3 10 12, .five 3 10 13, .five 3 10 14] rfl) rfl
private def atomBlock1685to1745 : Segment Atom := Segment.join 60 atomBlock1685to1715 atomBlock1715to1745 rfl
private def atomBlock1745to1775 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.five 3 10 15, .endpoint 3 11, .five 3 11 12, .five 3 11 13, .five 3 11 14, .five 3 11 15, .endpoint 3 12, .five 3 12 13, .five 3 12 14, .five 3 12 15, .endpoint 3 13, .five 3 13 14, .five 3 13 15, .endpoint 3 14, .five 3 14 15] rfl) (Segment.leaf 15 [.endpoint 3 15, .endpoint 4 7, .five 4 7 8, .five 4 7 9, .five 4 7 10, .five 4 7 11, .five 4 7 12, .five 4 7 13, .five 4 7 14, .five 4 7 15, .endpoint 4 8, .five 4 8 9, .five 4 8 10, .five 4 8 11, .five 4 8 12] rfl) rfl
private def atomBlock1775to1805 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.five 4 8 13, .five 4 8 14, .five 4 8 15, .endpoint 4 9, .five 4 9 10, .five 4 9 11, .five 4 9 12, .five 4 9 13, .five 4 9 14, .five 4 9 15, .endpoint 4 10, .five 4 10 11, .five 4 10 12, .five 4 10 13, .five 4 10 14] rfl) (Segment.leaf 15 [.five 4 10 15, .endpoint 4 11, .five 4 11 12, .five 4 11 13, .five 4 11 14, .five 4 11 15, .endpoint 4 12, .five 4 12 13, .five 4 12 14, .five 4 12 15, .endpoint 4 13, .five 4 13 14, .five 4 13 15, .endpoint 4 14, .five 4 14 15] rfl) rfl
private def atomBlock1745to1805 : Segment Atom := Segment.join 60 atomBlock1745to1775 atomBlock1775to1805 rfl
private def atomBlock1685to1805 : Segment Atom := Segment.join 120 atomBlock1685to1745 atomBlock1745to1805 rfl
private def atomBlock1805to1835 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.endpoint 4 15, .endpoint 5 8, .five 5 8 9, .five 5 8 10, .five 5 8 11, .five 5 8 12, .five 5 8 13, .five 5 8 14, .five 5 8 15, .endpoint 5 9, .five 5 9 10, .five 5 9 11, .five 5 9 12, .five 5 9 13, .five 5 9 14] rfl) (Segment.leaf 15 [.five 5 9 15, .endpoint 5 10, .five 5 10 11, .five 5 10 12, .five 5 10 13, .five 5 10 14, .five 5 10 15, .endpoint 5 11, .five 5 11 12, .five 5 11 13, .five 5 11 14, .five 5 11 15, .endpoint 5 12, .five 5 12 13, .five 5 12 14] rfl) rfl
private def atomBlock1835to1865 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.five 5 12 15, .endpoint 5 13, .five 5 13 14, .five 5 13 15, .endpoint 5 14, .five 5 14 15, .endpoint 5 15, .endpoint 6 9, .five 6 9 10, .five 6 9 11, .five 6 9 12, .five 6 9 13, .five 6 9 14, .five 6 9 15, .endpoint 6 10] rfl) (Segment.leaf 15 [.five 6 10 11, .five 6 10 12, .five 6 10 13, .five 6 10 14, .five 6 10 15, .endpoint 6 11, .five 6 11 12, .five 6 11 13, .five 6 11 14, .five 6 11 15, .endpoint 6 12, .five 6 12 13, .five 6 12 14, .five 6 12 15, .endpoint 6 13] rfl) rfl
private def atomBlock1805to1865 : Segment Atom := Segment.join 60 atomBlock1805to1835 atomBlock1835to1865 rfl
private def atomBlock1865to1895 : Segment Atom := Segment.join 30 (Segment.leaf 15 [.five 6 13 14, .five 6 13 15, .endpoint 6 14, .five 6 14 15, .endpoint 6 15, .endpoint 7 10, .five 7 10 11, .five 7 10 12, .five 7 10 13, .five 7 10 14, .five 7 10 15, .endpoint 7 11, .five 7 11 12, .five 7 11 13, .five 7 11 14] rfl) (Segment.leaf 15 [.five 7 11 15, .endpoint 7 12, .five 7 12 13, .five 7 12 14, .five 7 12 15, .endpoint 7 13, .five 7 13 14, .five 7 13 15, .endpoint 7 14, .five 7 14 15, .endpoint 7 15, .endpoint 8 11, .five 8 11 12, .five 8 11 13, .five 8 11 14] rfl) rfl
private def atomBlock1895to1926 : Segment Atom := Segment.join 31 (Segment.leaf 15 [.five 8 11 15, .endpoint 8 12, .five 8 12 13, .five 8 12 14, .five 8 12 15, .endpoint 8 13, .five 8 13 14, .five 8 13 15, .endpoint 8 14, .five 8 14 15, .endpoint 8 15, .endpoint 9 12, .five 9 12 13, .five 9 12 14, .five 9 12 15] rfl) (Segment.leaf 16 [.endpoint 9 13, .five 9 13 14, .five 9 13 15, .endpoint 9 14, .five 9 14 15, .endpoint 9 15, .endpoint 10 13, .five 10 13 14, .five 10 13 15, .endpoint 10 14, .five 10 14 15, .endpoint 10 15, .endpoint 11 14, .five 11 14 15, .endpoint 11 15, .endpoint 12 15] rfl) rfl
private def atomBlock1865to1926 : Segment Atom := Segment.join 61 atomBlock1865to1895 atomBlock1895to1926 rfl
private def atomBlock1805to1926 : Segment Atom := Segment.join 121 atomBlock1805to1865 atomBlock1865to1926 rfl
private def atomBlock1685to1926 : Segment Atom := Segment.join 241 atomBlock1685to1805 atomBlock1805to1926 rfl
private def atomBlock1444to1926 : Segment Atom := Segment.join 482 atomBlock1444to1685 atomBlock1685to1926 rfl
private def atomBlock963to1926 : Segment Atom := Segment.join 963 atomBlock963to1444 atomBlock1444to1926 rfl
private def atomBlock0to1926 : Segment Atom := Segment.join 1926 atomBlock0to963 atomBlock963to1926 rfl
private def fastTab (x : Atom) : Option Atom := atomBlock0to1926.lookup x.index
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tabRead_eq_fastTab (x : Atom) : tabRead x = fastTab x := by
  apply Eq.trans (b := atomBlock0to1926.values[x.index]?)
  · exact arrayReadOfListEq _ _ rfl _
  · exact atomBlock0to1926.lookup_eq _

end Compacted

theorem complete_atom_table_eq :
    Original.atomBlock0to1926 = Compacted.atomBlock0to1926 := by rfl

theorem complete_lookup_eq :
    Original.atomBlock0to1926.lookup = Compacted.atomBlock0to1926.lookup := by rfl

theorem complete_fastTab_eq : Original.fastTab = Compacted.fastTab := by rfl

theorem complete_entries_eq : Original.entries = Compacted.entries := by rfl

theorem complete_table_count_eq : Compacted.atomBlock0to1926.count = 1926 := by rfl

theorem complete_array_to_compacted_table_eq :
    Original.entries.toList = Compacted.atomBlock0to1926.values := by rfl

#print axioms complete_atom_table_eq
#print axioms complete_lookup_eq
#print axioms complete_fastTab_eq
#print axioms complete_entries_eq
#print axioms complete_table_count_eq
#print axioms complete_array_to_compacted_table_eq
#print axioms Original.tabRead_eq_fastTab
#print axioms Compacted.tabRead_eq_fastTab

end OMA.E107ReachCNF
