import Gap

open OMA.S_oeis_a214294

namespace PentominoPhysical

/-- Tiles of the physical packing in earlier rows of the chosen strip.
Retaining the entire tile also retains the two transverse overhang cells. -/
def earlier {n : Nat} (active : Slot n → Prop) (depth cut : Nat)
    (p : Nat × Nat) : Prop :=
  ∃ q : Slot n, active q ∧ q.1.val < cut ∧ q.2.1.val < depth ∧ p ∈ footprint q

def anchored {n : Nat} (active : Slot n → Prop) (depth cut : Nat)
    (p : Nat × Nat) : Prop :=
  ∃ q : Slot n, active q ∧ q.1.val = cut ∧ q.2.1.val < depth ∧ p ∈ footprint q

theorem column_bounds {n : Nat} {q : Slot n} {p : Nat × Nat}
    (hp : p ∈ footprint q) : q.2.1.val ≤ p.2 ∧ p.2 ≤ q.2.1.val+2 := by
  rcases p with ⟨r,c⟩
  have hb := q.2.2.2.isLt
  simp only [footprint,vCells,Finset.mem_union,Finset.mem_image,
    Finset.mem_range,Prod.mk.injEq] at hp
  rcases hp with ⟨k,hk,hr,hc⟩ | ⟨k,hk,hr,hc⟩ <;> dsimp <;> omega

theorem earlier_succ {n depth cut : Nat} (active : Slot n → Prop) (p : Nat × Nat) :
    earlier active depth (cut+1) p ↔ earlier active depth cut p ∨ anchored active depth cut p := by
  constructor
  · rintro ⟨q,hq,lt,hj,hp⟩
    by_cases old : q.1.val < cut
    · exact Or.inl ⟨q,hq,old,hj,hp⟩
    · exact Or.inr ⟨q,hq,by omega,hj,hp⟩
  · rintro (⟨q,hq,lt,hj,hp⟩ | ⟨q,hq,eq,hj,hp⟩) <;>
      exact ⟨q,hq,by omega,hj,hp⟩

theorem earlier_future_empty {n depth cut j : Nat} (active : Slot n → Prop) :
    ¬ earlier active depth cut (cut+2,j) := by
  rintro ⟨q,_,lt,_,hp⟩
  have b := (row_bounds hp).2
  change cut+2 ≤ q.1.val+2 at b
  omega

theorem transverse_overhang {n depth cut : Nat} {active : Slot n → Prop}
    {p : Nat × Nat} (used : earlier active depth cut p ∨ anchored active depth cut p) :
    p.2 < depth+2 := by
  rcases used with ⟨q,_,_,lt,hp⟩ | ⟨q,_,_,lt,hp⟩ <;>
    have h := (column_bounds hp).2 <;> omega

/-- One assignment extracted from the registered packing works for every strip
depth and every chronological cut. It gives the actual hole test and rules
out all collisions between new anchors and the incoming two-row frontier. -/
theorem physical_sweep {n : Nat} {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) :
    ∃ active : Slot n → Prop,
      (∀ p q r, active q → active r → p∈footprint q → p∈footprint r → q=r) ∧
      (∀ depth cut p, earlier active depth cut p → ¬ anchored active depth cut p) ∧
      (∀ depth cut j, depth≤n → cut<n → j<depth →
        ((cut,j) ∈ ((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id ↔
          ¬ (earlier active depth cut (cut,j) ∨ anchored active depth cut (cut,j)))) := by
  classical
  obtain ⟨active,cover,unique⟩ := physical_assignment pack
  refine ⟨active,unique,?_,?_⟩
  · rintro depth cut p ⟨q,hq,lt,_,hp⟩ ⟨r,hr,eq,_,hp'⟩
    have same := unique p q r hq hr hp hp'
    subst r
    omega
  · intro depth cut j dn cn jd
    have board : (cut,j) ∈ (Finset.range n) ×ˢ (Finset.range n) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr cn,Finset.mem_range.mpr (by omega)⟩
    have strip : (cut,j)∈F.biUnion id ↔
        earlier active depth cut (cut,j) ∨ anchored active depth cut (cut,j) := by
      constructor
      · intro hp
        obtain ⟨q,hq,hp⟩ := (cover (cut,j)).mp hp
        have x := (row_bounds hp).1
        have y := (column_bounds hp).1
        change q.1.val≤cut at x
        change q.2.1.val≤j at y
        by_cases lt : q.1.val<cut
        · exact Or.inl ⟨q,hq,lt,by omega,hp⟩
        · exact Or.inr ⟨q,hq,by omega,by omega,hp⟩
      · rintro (⟨q,hq,_,_,hp⟩ | ⟨q,hq,_,_,hp⟩) <;>
          exact (cover (cut,j)).mpr ⟨q,hq,hp⟩
    rw [Finset.mem_sdiff, and_iff_right board, strip]

end PentominoPhysical

#print axioms PentominoPhysical.physical_sweep
#print axioms PentominoPhysical.earlier_succ
#print axioms PentominoPhysical.earlier_future_empty
#print axioms PentominoPhysical.transverse_overhang
