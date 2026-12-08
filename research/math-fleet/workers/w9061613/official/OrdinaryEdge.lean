import PhysicalSeam
import OrdinaryPatterns

namespace PentominoPhysical
open PentominoOrdinaryFrontier (holes phase pattern pattern_bit holes_bound validEntry validSeams
  Buckets labels contains_prefix seam_entry periodic_phase allowed)
open OMA.S_oeis_a214294

theorem visible_cell {n d k y : Nat} {active : Slot n → Prop} (yd : y<d) :
    (∃ q, active q ∧ (k,y)∈footprint q) ↔
      earlier active d k (k,y) ∨ anchored active d k (k,y) := by
  constructor
  · rintro ⟨q,hq,hp⟩
    have x := (row_bounds hp).1
    have z := (column_bounds hp).1
    change q.1.val≤k at x
    change q.2.1.val≤y at z
    by_cases early : q.1.val<k
    · exact Or.inl ⟨q,hq,early,by omega,hp⟩
    · exact Or.inr ⟨q,hq,by omega,by omega,hp⟩
  · rintro (⟨q,hq,_,_,hp⟩|⟨q,hq,_,_,hp⟩) <;> exact ⟨q,hq,hp⟩

theorem reflected_cell {n : Nat} {active : Slot n → Prop} {p : Nat × Nat}
    (x : p.1<n) (y : p.2<n) :
    (∃ q, reflectedActive active q ∧ p∈footprint q) ↔
    (∃ q, active q ∧ flipPoint n p∈footprint q) := by
  constructor
  · rintro ⟨q,hq,hp⟩
    exact ⟨flipSlot q,hq,(flip_membership q p x y).mp hp⟩
  · rintro ⟨q,hq,hp⟩
    refine ⟨flipSlot q,?_,?_⟩
    · simpa only [reflectedActive,flipSlot_twice] using hq
    · apply (flip_membership (flipSlot q) p x y).mpr
      simpa only [flipSlot_twice] using hp

theorem pattern_mask {p x : Nat} (kind : p<4) (H : Nat × Nat → Prop)
    (exactH : ∀ y<15, H (x,y) ↔ pattern p x y) :
    rowMask 15 x H=holes (phase p x) := by
  apply Nat.eq_of_testBit_eq
  intro y
  by_cases hy : y<15
  · have bits : (rowMask 15 x H).testBit y=true ↔ (holes (phase p x)).testBit y=true := by
      rw [rowMask_bit,pattern_bit kind x y hy,and_iff_right hy]
      exact exactH y hy
    cases (rowMask 15 x H).testBit y <;> cases (holes (phase p x)).testBit y <;> simp_all
  · have bit : (holes (phase p x)).testBit y=false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (holes_bound kind x) (Nat.pow_le_pow_right (by decide) (by omega))
    classical
    simp [rowMask,PentominoSector18.Encode.gather_bit,hy,bit]

def defect {n : Nat} (F : Finset (Finset (Nat × Nat))) (p : Nat × Nat) :=
  p∈((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id

theorem defect_iff {n : Nat} {active : Slot n → Prop} {F : Finset (Finset (Nat × Nat))}
    (occupancy : ∀ p, p∈F.biUnion id ↔ ∃ q, active q ∧ p∈footprint q)
    {p : Nat × Nat} (x : p.1<n) (y : p.2<n) :
    defect (n:=n) F p ↔ ¬∃ q, active q ∧ p∈footprint q := by
  have inside : p∈(Finset.range n) ×ˢ (Finset.range n) :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr x,Finset.mem_range.mpr y⟩
  simp [defect,Finset.mem_sdiff,inside,occupancy]

/-- For board side n≥30 the forward sweep ends at n-15 and the opposite
sweep ends at 13. The two unprocessed rows are checked directly in the
actual packing, so the residue relation concerns the full side n. -/
theorem ordinary_edge {n p q m : Nat} (large : 30≤n) (hp : p<4) (hq : q<4)
    {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F)
    (buckets : Buckets) (pos : 0<m)
    (cert : ∀ b<m, (buckets b).all (validEntry 15 m buckets)=true)
    (seams : ∀ b<m, (buckets b).all (validSeams 15 m buckets)=true)
    (origin : ∀ t<4, (labels buckets m 0).testBit (phase t 0)=true)
    (near : ∀ x<n-15, ∀ y<15, defect (n:=n) F (x,y) ↔ pattern p x y)
    (far : ∀ x<13, ∀ y<15, defect (n:=n) F (flipPoint n (x,y)) ↔ pattern q x y)
    (middle : ∀ x, x=n-15 ∨ x=n-15+1 → ∀ y<15, ¬defect (n:=n) F (x,y)) :
    allowed (n%6) p q=true := by
  obtain ⟨active,occupancy,unique⟩ := physical_assignment pack
  have direct := contains_prefix (d:=15) (p:=p) (limit:=n-15) buckets
    (physicalFront active 15) pos hp cert (by rw [front_zero]; exact origin p hp) (by
      intro x hx
      rw [←pattern_mask hp (defect (n:=n) F) (near x hx)]
      apply physical_successor _ unique
      intro y hy
      rw [defect_iff occupancy (by dsimp; omega) (by dsimp; omega),visible_cell hy])
  let R := fun z => defect (n:=n) F (flipPoint n z)
  have other := contains_prefix (d:=15) (p:=q) (limit:=13) buckets
    (physicalFront (reflectedActive active) 15) pos hq cert (by rw [front_zero]; exact origin q hq) (by
      intro x hx
      rw [←pattern_mask hq R (far x hx)]
      apply physical_successor R (reflected_unique unique)
      intro y hy
      have xf : (flipPoint n (x,y)).1<n := by dsimp [flipPoint]; omega
      have yf : (flipPoint n (x,y)).2<n := by dsimp [flipPoint]; omega
      change defect (n:=n) F (flipPoint n (x,y)) ↔ _
      rw [defect_iff occupancy xf yf,←reflected_cell (active:=active) (p:=(x,y)) (by dsimp; omega)
        (by dsimp; omega),visible_cell hy])
  have partners := physical_far (d:=15) (k:=n-15) (f:=13) active (by omega) unique (by
    intro x xx y hy
    by_contra no
    have hole := (defect_iff occupancy (p:=(x,y)) (by rcases xx with h|h <;> dsimp <;> omega)
      (by dsimp; omega)).mpr no
    exact middle x xx y hy hole)
  rw [periodic_phase (by omega : 15≤n-15)] at direct
  have relation := seam_entry buckets pos hp hq (Nat.mod_lt _ (by decide))
    seams direct other partners
  have residue : ((n-15)%6+15)%6=n%6 := by omega
  simpa only [residue] using relation

end PentominoPhysical
#print axioms PentominoPhysical.pattern_mask
#print axioms PentominoPhysical.reflected_cell
#print axioms PentominoPhysical.ordinary_edge
