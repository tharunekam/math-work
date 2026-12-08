import Physical
import CornerCrop

open OMA.S_oeis_a214294 PentominoPhysical PentominoCornerCrop

namespace PentominoOfficialCorner

def asTile {n : Nat} (q : Slot n) : Tile :=
  ⟨q.1.val,q.2.1.val,q.2.2.1.val,q.2.2.2.val⟩

theorem cells_cover (t : Tile) (p : Nat × Nat) :
    p ∈ vCells t.row t.col t.a t.b ↔ covers t p := by
  rcases p with ⟨r,c⟩
  simp only [vCells, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq,
    covers, PentominoCornerPairs.Hits]
  constructor
  · rintro (⟨k,hk,hr,hc⟩ | ⟨k,hk,hr,hc⟩) <;> omega
  · rintro (⟨hr,hlo,hhi⟩ | ⟨hc,hlo,hhi⟩)
    · exact Or.inl ⟨c-t.col,by omega,by omega,by omega⟩
    · exact Or.inr ⟨r-t.row,by omega,by omega,by omega⟩

theorem footprint_iff {n : Nat} (q : Slot n) (p : Nat × Nat) :
    p ∈ footprint q ↔ covers (asTile q) p := cells_cover _ _

/-- An actual packing on the official board produces a Boolean-style selection of
finite corner candidates. Core coverage is exact and conflicts are excluded even
in the two-cell margin beyond the mandatory square. -/
theorem corner_assignment {n d : Nat} {F : Finset (Finset (Nat × Nat))}
    (pack : IsPacking n F) (depth : d ≤ n) :
    ∃ active : Tile → Prop,
      (∀ t, active t → t ∈ candidates d) ∧
      (∀ p : Nat × Nat, p.1 < d → p.2 < d →
        (p ∈ (((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id) ↔
         ¬ ∃ t, active t ∧ covers t p)) ∧
      (∀ p t u, active t → active u → covers t p → covers u p → t = u) := by
  obtain ⟨chosen,cover,unique⟩ := physical_assignment pack
  let active (t : Tile) := t ∈ candidates d ∧ ∃ q, chosen q ∧ t = asTile q
  refine ⟨active,fun _ h => h.1,?_,?_⟩
  · intro p hr hc
    have board : p ∈ (Finset.range n) ×ˢ (Finset.range n) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    constructor
    · rintro hole ⟨t,ht,hit⟩
      obtain ⟨_,q,hq,rfl⟩ := ht
      exact (Finset.mem_sdiff.mp hole).2 ((cover p).mpr ⟨q,hq,(footprint_iff q p).mpr hit⟩)
    · intro vacant
      apply Finset.mem_sdiff.mpr
      refine ⟨board,?_⟩
      intro present
      obtain ⟨q,hq,hp⟩ := (cover p).mp present
      have hit := (footprint_iff q p).mp hp
      have ha : (asTile q).a ≤ 1 := Nat.le_of_lt_succ q.2.2.1.isLt
      have hb : (asTile q).b ≤ 1 := Nat.le_of_lt_succ q.2.2.2.isLt
      exact vacant ⟨asTile q,⟨containing_tile ha hb hr hc hit,q,hq,rfl⟩,hit⟩
  · intro p t u ht hu coverT coverU
    obtain ⟨_,q,hq,rfl⟩ := ht
    obtain ⟨_,r,hr,rfl⟩ := hu
    exact congrArg asTile (unique p q r hq hr ((footprint_iff q p).mpr coverT)
      ((footprint_iff r p).mpr coverU))

end PentominoOfficialCorner

#print axioms PentominoOfficialCorner.corner_assignment
