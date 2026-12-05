import FleetHelpers.PairDegreeFrontier

namespace FleetHelpers.PairClassificationCohort

open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier FleetHelpers.PairDegreeFrontier

structure Parent where
  mask : Nat
  required : Nat
  listed : List Nat

/-- A parent row records the true size of the deletion and every possible link
with the correct total and the two necessary types of degree bounds. -/
def Classified (n total cap : Nat) (p : Parent) : Prop :=
  (present (triples n).length p.mask).length + p.required = total ∧
  ∀ m : Nat, (present (pairs n).length m).length = p.required →
    Legal n p.mask m → MeetsMinimum n p.mask p.required m → MeetsPairs n p.mask total cap m →
    ∃ a ∈ p.listed, present (pairs n).length a = present (pairs n).length m

def AllClassified (n total cap : Nat) (parents : List Parent) : Prop :=
  ∀ p ∈ parents, Classified n total cap p

theorem start (n total cap : Nat) : AllClassified n total cap [] := by
  intro _ h
  exact False.elim (List.not_mem_nil h)

theorem cons {n total cap : Nat} {p : Parent} {parents : List Parent}
    (row : Classified n total cap p) (remaining : AllClassified n total cap parents) :
    AllClassified n total cap (p :: parents) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | h
  · exact row
  · exact remaining _ h

theorem join {n total cap : Nat} {xs ys : List Parent}
    (left : AllClassified n total cap xs) (right : AllClassified n total cap ys) :
    AllClassified n total cap (xs ++ ys) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact left p h
  · exact right p h

/-- Look up a classified deletion by its numeric mask alone. -/
theorem of_mask {n total cap : Nat} {parents : List Parent}
    (all : AllClassified n total cap parents) (b : Nat) (hb : b ∈ parents.map Parent.mask)
    (m : Nat) (want : Nat) (sum : (present (triples n).length b).length + want = total)
    (card : (present (pairs n).length m).length = want)
    (safe : Legal n b m) (one : MeetsMinimum n b want m) (two : MeetsPairs n b total cap m) :
    ∃ p ∈ parents, p.mask = b ∧
      ∃ a ∈ p.listed, present (pairs n).length a = present (pairs n).length m := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
  obtain ⟨known,complete⟩ := all p hp
  have equal : p.required = want := by omega
  exact ⟨p,hp,rfl,complete m (card.trans equal.symm) safe (equal.symm ▸ one) two⟩

end FleetHelpers.PairClassificationCohort
