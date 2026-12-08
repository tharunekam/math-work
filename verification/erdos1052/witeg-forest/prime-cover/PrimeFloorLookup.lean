module
prelude
public import PrimeFloorSound
@[expose] public section
namespace WitegPrimePoolCover
open WitegFiniteAbundance

theorem live_of_prime_at {w L Z p d j : Nat} {tags : List Nat} {es : List (List Entry)}
    {floors : List (Nat × Nat)} (cert : checkedFloors w L Z tags es floors = true)
    (hj : j<6) (mem : (p,d) ∈ slabCandidates (L*2^j) w tags (early w))
    (prime : ∀ q, q ∣ p → q=1 ∨ q=p) : (p,d) ∈ es.flatMap survivors := by
  obtain ⟨first,_⟩ := Bool.and_eq_true_iff.mp cert
  have size : es.length = 6 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp first).1
  have hindex : j < es.length := size ▸ hj
  have bound : j < ((List.range 6).zip es).length := by
    simp only [List.length_zip,List.length_range,size,Nat.min_self]
    exact hj
  have atJ : (j,es[j]) ∈ (List.range 6).zip es := by
    have atIndex := List.getElem_mem bound
    simpa only [List.getElem_zip,List.getElem_range] using atIndex
  have hit := covers (checkedSlab cert atJ) mem prime
  exact List.mem_flatMap.mpr ⟨es[j],List.getElem_mem hindex,hit⟩

theorem recorded_floor_le {w L Z q f : Nat} {tags : List Nat} {es : List (List Entry)}
    {floors : List (Nat × Nat)} (cert : checkedFloors w L Z tags es floors = true)
    (recorded : (q,f) ∈ floors) : f = floorFor L Z q tags (es.flatMap survivors) := by
  rw [← checkedFloorValues cert] at recorded
  obtain ⟨t,_,pair⟩ := List.mem_map.mp recorded
  have eq : t=q := congrArg Prod.fst pair
  subst t
  exact (congrArg Prod.snd pair).symm

/-- Directly compare a recorded numeric floor to a true charged prime in
any of the six explicit slabs of its individual arithmetic block. -/
theorem recorded_floor_le_prime {w L Z p d j q f : Nat} {tags : List Nat} {es : List (List Entry)}
    {floors : List (Nat × Nat)} (cert : checkedFloors w L Z tags es floors = true)
    (recorded : (q,f) ∈ floors) (hj : j<6)
    (mem : (p,d) ∈ slabCandidates (L*2^j) w tags (early w))
    (prime : ∀ t, t ∣ p → t=1 ∨ t=p) (hd : 1<d)
    (assigned : ((tags.filter (fun t => d % t == 0)).min?).getD 0 = q)
    (L_low : L ≤ p) (q_low : 2*q-1 ≤ p) : f ≤ p := by
  rw [recorded_floor_le cert recorded]
  exact floor_le_charged (live_of_prime_at cert hj mem prime) hd assigned L_low q_low

theorem recorded_floor_le_future {w L Z q f p : Nat} {tags : List Nat} {es : List (List Entry)}
    {floors : List (Nat × Nat)} (cert : checkedFloors w L Z tags es floors = true)
    (recorded : (q,f) ∈ floors) (L_low : L ≤ p) (q_low : 2*q-1 ≤ p)
    (large : min (64*L) (2*q*min L Z-1) ≤ p) : f ≤ p := by
  rw [recorded_floor_le cert recorded]
  exact floor_le_future L_low q_low large

#print axioms recorded_floor_le_prime
end WitegPrimePoolCover
