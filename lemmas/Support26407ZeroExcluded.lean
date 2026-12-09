prelude
import Support26407ZeroMass
import Support26407ZeroValues
import Support26407ZeroFree
import Support26407SieveFloor

namespace Support26407ZeroConclusion
open Support26407DirectMasks Support26407PackingRows Support26407PackingPhysical
open Support26407FactorSupport Repeated41TailRows Force8191Euler Support26407PackingMass
open Support26407PackingCosts Support26407ZeroCheck

private theorem allowed (arm : Arm) {V : List Nat} (nd : V.Nodup) (base : anchors arm ⊆ V)
    {q : Nat} (hq : q∈remainder V (core arm (actual arm V))) : q∉banned arm := by
  obtain ⟨_,fields⟩ := Support26407SieveBox.outside_fields arm V nd base
  obtain ⟨hv,allowed⟩ := fields q hq
  intro h
  apply allowed
  apply List.mem_append_left
  rcases List.mem_append.mp h with hbase | name
  · exact List.mem_append_left _ hbase
  · apply List.mem_append_right
    rw [show Support26407DirectMasks.selected arm (actual arm V) =
      (names arm).filter (fun x => V.contains x) from Support26407PhysicalMask.choose_encode _ _]
    exact List.mem_filter.mpr ⟨name,List.contains_iff_mem.mpr hv⟩

/-- A checked row contradicts the actual support balance using only the registered
ordinary supplier laws and the branch's known core and exceptional lower bounds. -/
theorem exclude_row (arm : Arm) (r : Row) (verified : Support26407ZeroValues.valid arm r = true)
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
  have outside (q : Nat) (hq : q∈out) : f<q ∧ q∉banned arm := by
    change q∈remainder V (core arm r.mask) at hq
    change Support26407SieveBox.minPrime (core arm r.mask)<q ∧ q∉banned arm
    rw [row] at hq ⊢
    exact ⟨Support26407SieveFloor.actual_large arm base hU hV pos child balance hq,allowed arm nd base hq⟩
  obtain ⟨weights,short⟩ := Bool.and_eq_true_iff.mp verified
  have total := Support26407ZeroMass.total laws ordinary simple r.prices Support26407ZeroFree.freeRoots
    f (banned arm) outside (fun q a b ha hA hB eq hi prime =>
      Support26407ZeroFree.freeRoots_complete q a b ha hA hB eq
        (Nat.lt_of_le_of_lt (Nat.le_max_left ..) hi) prime)
    (fun s nz sub q a b exp form hi ok prime => sound weights nz sub exp form hi ok prime)
  exact Support26407PackingMass.exclude hu hv V K out pos laws.parts
    (denominator_pos out (fun p h => (ordinary p (outside_mem laws h)).1.1))
    (cost out) (fun _ h => cover out h) total (of_decide_eq_true short) balance

#print axioms exclude_row
end Support26407ZeroConclusion
