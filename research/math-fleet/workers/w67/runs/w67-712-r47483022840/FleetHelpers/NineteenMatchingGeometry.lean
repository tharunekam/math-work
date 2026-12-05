import FleetHelpers.HeavyMatchings

namespace FleetHelpers.NineteenMatchingGeometry

open FleetHelpers.HeavyMatchings

/-- Lexicographic index of an increasing triple on eighteen vertices. -/
def chooseTwo (n : Nat) := n*(n-1)/2
def chooseThree (n : Nat) := n*(n-1)*(n-2)/6

def tripleIndex (a b c : Nat) : Nat :=
  (chooseThree 18 - chooseThree (18-a)) + (chooseTwo (17-a) - chooseTwo (18-b)) + (c-b-1)

/-- Read the bit of the triple extending an increasing pair by w. -/
def containsThird (old : Nat) (e : Pair) (w : Nat) : Bool :=
  if w == e.1 || w == e.2 then false
  else if w < e.1 then old.testBit (tripleIndex w e.1 e.2)
  else if w < e.2 then old.testBit (tripleIndex e.1 w e.2)
  else old.testBit (tripleIndex e.1 e.2 w)

def heavy (old : Nat) (e : Pair) : Bool :=
  decide (e.1 < e.2 ∧ e.2 < 18) && decide (11 ≤ ((List.range 18).filter (containsThird old e)).length)

def pairs : List Pair :=
  (List.range 18).flatMap fun i =>
    ((List.range 18).filter (fun j => decide (i < j))).map (fun j => (i,j))

def legalMatching (old : Nat) (es : List Pair) : Bool :=
  decide (es.length = 9) && decide ((endpoints es).Perm (List.range 18)) && es.all (heavy old)

theorem legalMatching_sound {old : Nat} {es : List Pair} (h : legalMatching old es = true) :
    es.length = 9 ∧ (endpoints es).Perm (List.range 18) ∧ ∀ e ∈ es, heavy old e = true := by
  obtain ⟨both, hall⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hsize, hperm⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨of_decide_eq_true hsize, of_decide_eq_true hperm, List.all_eq_true.mp hall⟩

theorem exclude (old : Nat) (ms : List (List Pair))
    (valid : ∀ es ∈ ms, legalMatching old es = true)
    (remaining : (pairs.filter (fun e => decide (e ∉ ms.flatten))).length < 90)
    (link : Pair → Bool) (d : Nat → Nat) (size : (pairs.filter link).length = 90)
    (total : ((List.range 18).map d).sum = 180)
    (cuts : ∀ e, heavy old e = true → 20 + (if link e then 1 else 0) ≤ d e.1 + d e.2) :
    False :=
  exclude_ninety pairs (heavy old) link d ms (fun es he => legalMatching_sound (valid es he))
    size total cuts remaining

end FleetHelpers.NineteenMatchingGeometry
