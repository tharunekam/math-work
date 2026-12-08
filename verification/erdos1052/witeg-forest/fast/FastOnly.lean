module
prelude
public import Lookup
@[expose] public section
namespace WitegFastLookup
open WitegFiniteAbundance

def trial (L d v : Nat) (permit : Nat → Bool) : Option (Nat × Nat) :=
  let p := 2 ^ slabExponent L v * v - 1
  if v < L ∧ L ≤ p ∧ p < 2*L ∧ permit p then some (p,d) else none

def scan (L w d : Nat) (permit : Nat → Bool) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, v =>
    if L ≤ v ∧ 0 < w then [] else
      let rest := scan L w d permit fuel (v*w)
      match trial L d v permit with | none => rest | some hit => hit :: rest

def fast (L w : Nat) (tags : List Nat) (permit : Nat → Bool) : List (Nat × Nat) :=
  (tagProducts L tags).flatMap fun d => scan L w d permit (L.log2+1) d

end WitegFastLookup
