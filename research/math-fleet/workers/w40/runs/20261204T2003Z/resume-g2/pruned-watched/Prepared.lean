import Watched

namespace W40Watched

def runPrepared {C : Type} (db : Nat → Option Nat) (unitIds : Array Nat)
    (buckets : Slots (List Nat)) (pairs : Slots (Nat × Nat)) (rounds fuel : Nat)
    (next : Nat → C → Option (Nat × C)) (cursor : C) : Bool :=
  let lookup := fun j => (unitIds[j]?).bind db
  let s : State := {buckets := buckets, pairs := pairs}
  ((seed lookup unitIds.size 0 s).bind
    (W40SignedDPLL.check next assign (close db rounds) fuel 0 cursor)).isSome

/-- Initial watches are arbitrary hints. The empty mask and the database lookup
for every inferred unit are the only semantic prerequisites. -/
theorem prepared_sound {C : Type} (db : Nat → Option Nat) (unitIds : Array Nat)
    (buckets : Slots (List Nat)) (pairs : Slots (Nat × Nat)) (rounds fuel : Nat)
    (next : Nat → C → Option (Nat × C)) (cursor : C)
    (h : runPrepared db unitIds buckets pairs rounds fuel next cursor = true) :
    ¬ ∃ v, DbSat v db := by
  rintro ⟨v,hv⟩
  let lookup := fun j : Nat => (unitIds[j]?).bind db
  have hc : DbSat v lookup := by
    intro j c hj
    cases he : unitIds[j]? with
    | none => simp [lookup,he] at hj
    | some i => exact hv i c (by simpa [lookup,he] using hj)
  let init : State := {buckets := buckets, pairs := pairs}
  obtain ⟨s,hi,hs⟩ := seed_sound hc unitIds.size 0 init (W40Mask.empty_fits v)
  cases hr : W40SignedDPLL.check next assign (close db rounds) fuel 0 cursor s with
  | none =>
    change ((seed lookup unitIds.size 0 init).bind _).isSome = true at h
    simp [hi,hr] at h
  | some t =>
    exact W40SignedDPLL.check_sound next assign (close db rounds) (fun k => v (k-1))
      (fun u => W40Mask.Fits v u.blocked) (fun _ _ _ hm he => W40Mask.assign_sound hm he)
      (fun u hm => close_sound hv rounds u hm) fuel 0 cursor s t hr hs

end W40Watched
