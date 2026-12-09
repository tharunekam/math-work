prelude
import Support26407FirstMass
import Support26407FirstPhysicalCap
import Support26407FirstRows
import Support26407ZeroFree

namespace Support26407FirstConclusion
open Support26407DirectMasks Support26407PackingRows Support26407PackingPhysical
open Support26407FactorSupport Repeated41TailRows Force8191Euler Support26407PackingMass
open Support26407PackingCosts Support26407ZeroCheck

/-- A checked row contradicts the actual support balance using only the registered
ordinary supplier laws and the branch's known core and exceptional lower bounds. -/
theorem exclude_row (arm : Arm) (r : Support26407FirstCheck.Row)
    (verified : Support26407FirstValues.valid arm r = true)
    {V : List Nat} {u v seed : Nat} (nd : V.Nodup) (base : anchors arm ⊆ V)
    (row : r.mask = actual arm V) (hu : exceptionalFloor ≤ u) (hv : exceptionalFloor ≤ v)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (child : ∀ p∈V, ∀ t, PrimeDivisors t → t≠2 → t≠41 → t∣p+1 → t∈V)
    (unique : ∀ t∈V, ∀ p∈V, ∀ w∈V, t∣p+1 → t∣w+1 → p=w)
    (seedExclusive : ∀ t∈V, t∣2^seed+1 → ∀ p∈V, ¬t∣p+1) (ha : seed%4=2)
    (simple : ∀ p∈V, ∀ t∈V, ¬t*t∣p+1)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod) : False := by
  let K := core arm r.mask
  let out := remainder V K
  let f := Support26407SieveBox.minPrime K
  have pos (p : Nat) (hp : p∈V) : 0<p := Nat.lt_trans Nat.zero_lt_one (ordinary p hp).1.1
  have hp : 0<exceptionalFloor := by decide +kernel
  have hU := Nat.lt_of_lt_of_le hp hu
  have hV := Nat.lt_of_lt_of_le hp hv
  have laws : Laws V K out := by
    have h := actual_fields arm V base
    rw [←row] at h
    exact laws_of_seed nd h.1 h.2 child unique seedExclusive ha
  have outside := Support26407FirstPhysicalCap.outside_fields arm r row base laws ordinary hU hV balance
  have path := Support26407FirstPhysicalCap.cap arm r (Support26407FirstValues.checked_edges verified)
    laws ordinary outside hU hV balance
  have total := Support26407FirstMass.total laws ordinary simple (Support26407FirstCheck.rate r) path
    r.prices Support26407ZeroFree.freeRoots
    f (banned arm) outside (fun q a b ha hA hB eq hi prime =>
      Support26407ZeroFree.freeRoots_complete q a b ha hA hB eq
        (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hi) prime)
    (Support26407FirstValues.tagged verified)
  rw [← Support26407FirstValues.upper_eq arm r] at total
  exact Support26407PackingMass.exclude hu hv V K out pos laws.parts
    (denominator_pos out (fun p h => (ordinary p (outside_mem laws h)).1.1))
    (cost out) (fun _ h => cover out h) total (Support26407FirstValues.short verified) balance


theorem outside_ten (arm : Arm) {V : List Nat} {u v seed : Nat}
    (nd : V.Nodup) (base : anchors arm ⊆ V) (hu : exceptionalFloor ≤ u) (hv : exceptionalFloor ≤ v)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (child : ∀ p∈V, ∀ t, PrimeDivisors t → t≠2 → t≠41 → t∣p+1 → t∈V)
    (unique : ∀ t∈V, ∀ p∈V, ∀ w∈V, t∣p+1 → t∣w+1 → p=w)
    (seedExclusive : ∀ t∈V, t∣2^seed+1 → ∀ p∈V, ¬t∣p+1) (ha : seed%4=2)
    (simple : ∀ p∈V, ∀ t∈V, ¬t*t∣p+1)
    (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod) :
    actual arm V ∉ Support26407FirstRows.excluded arm := by
  intro h
  rw [←Support26407FirstRows.labels] at h
  obtain ⟨r,hr,key⟩ := List.mem_map.mp h
  exact exclude_row arm r (Support26407FirstRows.checked arm r hr) nd base key hu hv ordinary
    child unique seedExclusive ha simple balance

#print axioms exclude_row
#print axioms outside_ten
end Support26407FirstConclusion
