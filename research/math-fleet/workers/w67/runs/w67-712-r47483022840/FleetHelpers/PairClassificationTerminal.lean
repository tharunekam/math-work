import FleetHelpers.PairClassificationCohort

namespace FleetHelpers.PairClassificationTerminal

open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier FleetHelpers.PairDegreeFrontier
open FleetHelpers.PairClassificationCohort

def AllEmpty (ps : List Parent) : Prop := ∀ p ∈ ps, p.listed = []

theorem start : AllEmpty [] := by
  intro _ h
  exact False.elim (List.not_mem_nil h)

theorem cons {p : Parent} {ps : List Parent} (row : p.listed = []) (rest : AllEmpty ps) :
    AllEmpty (p :: ps) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact row
  · exact rest _ h

theorem join {xs ys : List Parent} (left : AllEmpty xs) (right : AllEmpty ys) :
    AllEmpty (xs ++ ys) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact left _ h
  · exact right _ h

theorem refute {n total cap : Nat} {ps : List Parent} (closed : AllClassified n total cap ps)
    (empty : AllEmpty ps) (b : Nat) (hb : b ∈ ps.map Parent.mask)
    (m want : Nat) (sum : (present (triples n).length b).length + want = total)
    (card : (present (pairs n).length m).length = want) (safe : Legal n b m)
    (one : MeetsMinimum n b want m) (two : MeetsPairs n b total cap m) : False := by
  obtain ⟨p,hp,_,a,ha,_⟩ := of_mask closed b hb m want sum card safe one two
  rw [empty p hp] at ha
  exact List.not_mem_nil ha

end FleetHelpers.PairClassificationTerminal
