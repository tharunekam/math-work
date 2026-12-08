module
public import FastEquiv
public import Init
@[expose] public section

namespace WitegSlabCertificates
open WitegFiniteAbundance WitegDonorFilter WitegFastLookup

/-- Cache one odd part across states that have the same lower bound. -/
def scanPart (L w d : Nat) : List (Nat × Nat) :=
  scan L w d (permitted w) (L.log2+1) d

theorem assemble {L w : Nat} {tags ds : List Nat} {expected : List (Nat × Nat)}
    (inputs : tagProducts L tags = ds) (outputs : ds.flatMap (scanPart L w) = expected) :
    slabCandidates L w tags (permitted w) = expected := by
  rw [slabCandidates_eq_fast]
  unfold fast
  rw [inputs]
  exact outputs

theorem step {α β : Type} {f : α → List β} {x : α} {xs : List α} {a b : List β}
    (here : f x = a) (later : xs.flatMap f = b) :
    (x::xs).flatMap f = a ++ b := by
  simp only [List.flatMap_cons, here, later]

theorem done {α β : Type} (f : α → List β) : [].flatMap f = [] := rfl

end WitegSlabCertificates
