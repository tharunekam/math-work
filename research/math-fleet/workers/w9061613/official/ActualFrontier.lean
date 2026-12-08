import PhysicalBand

namespace PentominoPhysical
open PentominoRowScan

theorem rowMask_lt (w row : Nat) (P : Nat × Nat → Prop) : rowMask w row P<2^w := by
  apply Nat.lt_pow_two_of_testBit
  intro y large
  cases h : (rowMask w row P).testBit y
  · rfl
  · have bad := ((rowMask_bit w row y P).mp h).1
    omega

noncomputable def physicalFront {n : Nat} (active : Slot n → Prop) (d k : Nat) :=
  let before := earlier active d k
  2^(d+2)*rowMask (d+2) k before + rowMask (d+2) (k+1) before

theorem decode_front {n d k : Nat} (active : Slot n → Prop) :
    physicalFront active d k / 2^(d+2) = rowMask (d+2) k (earlier active d k) ∧
    physicalFront active d k % 2^(d+2) = rowMask (d+2) (k+1) (earlier active d k) := by
  have low := rowMask_lt (d+2) (k+1) (earlier active d k)
  have positive : 0<2^(d+2) := Nat.two_pow_pos _
  constructor
  · unfold physicalFront
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt low,Nat.zero_add]
  · simp [physicalFront,Nat.mod_eq_of_lt low]

theorem rowMask_empty (w row : Nat) (P : Nat × Nat → Prop) (empty : ∀ y, ¬P (row,y)) :
    rowMask w row P=0 := by
  classical
  apply Nat.eq_of_testBit_eq
  intro y
  simp [rowMask,PentominoSector18.Encode.gather_bit,empty]

theorem front_zero {n d : Nat} (active : Slot n → Prop) : physicalFront active d 0=0 := by
  have empty (r : Nat) : rowMask (d+2) r (earlier active d 0)=0 := by
    apply rowMask_empty
    rintro y ⟨q,_,bad,_,_⟩
    omega
  simp [physicalFront,empty]

theorem input_front {n d k : Nat} (active : Slot n → Prop) (h : Nat) :
    input d (physicalFront active d k) h=scanBand active d k 0 h := by
  have same (r : Nat) : rowMask (d+2) r (partialCover active d k 0)=
      rowMask (d+2) r (earlier active d k) := by
    apply rowMask_congr
    intro y
    constructor
    · rintro (old|⟨q,_,_,bad,_⟩)
      · exact old
      · omega
    · exact Or.inl
  have dec := decode_front (d:=d) (k:=k) active
  simp only [input,scanBand,dec.1,dec.2,same,incoming_far_zero]

theorem output_front {n d k : Nat} (active : Slot n → Prop) (h : Nat) :
    output d (scanBand active d k d h)=physicalFront active d (k+1) := by
  have same (r : Nat) : rowMask (d+2) r (partialCover active d k d)=
      rowMask (d+2) r (earlier active d (k+1)) := by
    apply rowMask_congr
    intro y
    exact (earlier_succ active (r,y)).symm
  simp only [output,scanBand,physicalFront,same,Nat.add_assoc]

theorem scan_from_steps {d : Nat} (s : Nat → Band)
    (advance : ∀ j<d, ∃ c, extend j (s j) c=some (s (j+1))) (fuel j : Nat)
    (remaining : j+fuel=d) : s d∈scan fuel j (s j) := by
  induction fuel generalizing j with
  | zero =>
    have e : j=d := by omega
    subst j
    simp [scan]
  | succ fuel ih =>
    obtain ⟨c,ok⟩ := advance j (by omega)
    simp only [scan,List.mem_flatMap]
    refine ⟨c,orientations_complete c,?_⟩
    simpa only [ok] using ih (j+1) (by omega)

/-- Every genuine row transition of an actual selected packing is in the
independent finite anchor scan. The upper two extra mask bits are preserved. -/
theorem physical_successor {n d k : Nat} {active : Slot n → Prop} (H : Nat × Nat → Prop)
    (unique : ∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r)
    (condition : ∀ y<d, H (k,y) ↔ ¬(earlier active d k (k,y) ∨ anchored active d k (k,y))) :
    physicalFront active d (k+1)∈successors d (physicalFront active d k) (rowMask d k H) := by
  classical
  let h := rowMask d k H
  have clear : (physicalFront active d k/2^(d+2)) &&& h=0 := by
    rw [(decode_front (d:=d) (k:=k) active).1]
    apply Nat.eq_of_testBit_eq
    intro y
    by_cases present : h.testBit y=true
    · obtain ⟨yd,hole⟩ := (rowMask_bit d k y H).mp present
      have absent : ¬earlier active d k (k,y) := fun old => (condition y yd).mp hole (Or.inl old)
      simp [rowMask,PentominoSector18.Encode.gather_bit,absent]
    · have absent : h.testBit y=false := by cases bit : h.testBit y <;> simp_all
      simp [absent]
  unfold successors
  rw [if_pos clear,input_front]
  apply List.mem_map.mpr
  refine ⟨scanBand active d k d h,?_,output_front active h⟩
  apply scan_from_steps (fun j => scanBand active d k j h) _ d 0 (by omega)
  exact fun j hj => advance_scan H unique hj condition

open OMA.S_oeis_a214294 in
theorem packing_frontiers {n : Nat} {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F) :
    ∃ active : Slot n → Prop, (∀ d, physicalFront active d 0=0) ∧
    ∀ d k, d≤n → k<n →
      physicalFront active d (k+1)∈successors d (physicalFront active d k)
        (rowMask d k (fun p => p∈((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id)) := by
  obtain ⟨active,unique,_,holes⟩ := physical_sweep pack
  refine ⟨active,fun _ => front_zero active,?_⟩
  intro d k dn kn
  apply physical_successor _ unique
  exact fun y yd => holes d k y dn kn yd

end PentominoPhysical
#print axioms PentominoPhysical.decode_front
#print axioms PentominoPhysical.physical_successor
#print axioms PentominoPhysical.packing_frontiers
