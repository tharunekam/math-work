import SignedOfCut

namespace W117SignedReplay
open GreenHitting

def seedState (reds blues : List Nat) : State :=
  blues.foldl blue (assumeRed reds)

theorem noSeedModel {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f)
    (hi : initial.OK f) (reds blues tape : List Nat) (fuel : Nat)
    (valid : visit fuel (seedState reds blues) tape = some [])
    (hr : ∀ x ∈ reds, f x = true) (hb : ∀ x ∈ blues, f x = false) : False := by
  have bad : ¬ (seedState reds blues).OK f := fun hs =>
    visit_sound hn hp fuel _ tape [] hs valid
  obtain ⟨j, hj, red⟩ := signedOfCut hn hi (seedState reds blues) reds blues
    (by simp [seedState, same]) bad hr
  exact Bool.noConfusion ((hb j hj).symm.trans red)

end W117SignedReplay
#print axioms W117SignedReplay.noSeedModel
