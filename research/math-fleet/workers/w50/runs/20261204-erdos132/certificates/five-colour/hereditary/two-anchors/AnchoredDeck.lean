prelude
import Init.Data.List.Lemmas
import Init.Data.List.Range
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Bool

namespace Erdos132.AnchoredDeck

/-- Six slots of ten bits store the outside signatures, followed by three-bit
edge labels ordered by their larger endpoint and then by their smaller one. -/
def signature (card i : Nat) : Nat := (card >>> (10*i)) % 1024

def edge (card i j : Nat) : Nat :=
  (card >>> (60+3*(j*(j-1)/2+i))) % 8

def pack (size : Nat) (s : Nat → Nat) (e : Nat → Nat → Nat) : Nat :=
  (List.range size).foldl (fun total j =>
    total + (s j <<< (10*j)) +
      (List.range j).foldl (fun previous i =>
        previous + (e i j <<< (60+3*(j*(j-1)/2+i)))) 0) 0

def omitVertex (x i : Nat) : Nat := if i<x then i else i+1

def deletion (card x : Nat) : Nat :=
  pack 5 (fun i => signature card (omitVertex x i)) (fun i j => edge card (omitVertex x i) (omitVertex x j))

def prefixCard (card : Nat) : Nat :=
  card % 1099511627776 + (((card >>> 60) % 262144) <<< 40)

def join (a b h : Nat) : Nat :=
  a + (signature b 4 <<< 50) + ((((b >>> 78) % 4096) <<< 90)) + (h <<< 102)

def checkEdge (old new : List Nat) (a b h : Nat) : Bool :=
  let t := join a b h
  decide (t ∈ new) || (List.range 6).any (fun i => decide (deletion t i ∉ old))

def checkPair (old new : List Nat) (a b : Nat) : Bool :=
  if prefixCard a = prefixCard b ∧ signature a 4 < signature b 4 then
    (List.range 5).all (checkEdge old new a b)
  else true

def checkRows (old new rows : List Nat) : Bool :=
  rows.all fun a => old.all (checkPair old new a)

theorem verified_pair {old new rows : List Nat} (pass : checkRows old new rows = true)
    {a b h : Nat} (ha : a ∈ rows) (hb : b ∈ old)
    (shared : prefixCard a = prefixCard b) (ordered : signature a 4 < signature b 4)
    (valid : h < 5) (faces : ∀ i, i<6 → deletion (join a b h) i ∈ old) :
    join a b h ∈ new := by
  have pair := List.all_eq_true.mp (List.all_eq_true.mp pass a ha) b hb
  have colors : (List.range 5).all (checkEdge old new a b) = true := by
    simpa only [checkPair,if_pos (And.intro shared ordered)] using pair
  have hit := List.all_eq_true.mp colors h (List.mem_range.mpr valid)
  rcases Bool.or_eq_true_iff.mp hit with yes | missing
  · exact of_decide_eq_true yes
  · obtain ⟨i,mem,absent⟩ := List.any_eq_true.mp missing
    exact False.elim ((of_decide_eq_true absent) (faces i (List.mem_range.mp mem)))

end Erdos132.AnchoredDeck
#print axioms Erdos132.AnchoredDeck.verified_pair
