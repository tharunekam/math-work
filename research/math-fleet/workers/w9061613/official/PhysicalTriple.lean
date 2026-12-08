import NinePairPhysical
import TripleAll
namespace PentominoDoublePhysical
open OMA.S_oeis_a214294 PentominoPhysical

set_option maxRecDepth 10000 in
private theorem coord_inverse : ∀ k : Fin 225,
    PentominoTripleTable.index (PentominoTripleTable.coord k.val).1 (PentominoTripleTable.coord k.val).2=k.val ∧
    ((PentominoTripleTable.coord k.val).1<9 ∧ (PentominoTripleTable.coord k.val).2<9 ↔ k.val<81) := by
  decide +kernel

theorem code_inverse {k : Nat} (kv : k<225) :
    PentominoTripleTable.index (PentominoTripleTable.coord k).1 (PentominoTripleTable.coord k).2=k :=
  (coord_inverse ⟨k,kv⟩).1

theorem inner_iff {k : Nat} (kv : k<225) :
    ((PentominoTripleTable.coord k).1<9 ∧ (PentominoTripleTable.coord k).2<9) ↔ k<81 :=
  (coord_inverse ⟨k,kv⟩).2

open PentominoTripleTable (coord extra_decode)

theorem three_marked {a b k : Nat} (av : a<81) (bv : b<81) (kv : k<225) (p : Nat) :
    (PentominoTripleTable.marked a b k).testBit p=true ↔
    (p/17,p%17)=coord a ∨ (p/17,p%17)=coord b ∨ (p/17,p%17)=coord k := by
  have kc := PentominoTripleTable.all_positions ⟨k,kv⟩
  have decode := extra_decode ⟨k,kv⟩
  change PentominoTripleTable.extra k=17*(coord k).1+(coord k).2 at decode
  simp only [PentominoTripleTable.marked,Nat.testBit_or,Bool.or_eq_true,PentominoDirectDouble.marked_bit,
    Nat.testBit_two_pow,decide_eq_true_eq,decode,PentominoDirectDouble.point]
  have ca : coord a=(a/9,a%9) := by simp [coord,av]
  have cb : coord b=(b/9,b%9) := by simp [coord,bv]
  rw [ca,cb]
  have coordEq : (p/17,p%17)=coord k ↔ p/17=(coord k).1 ∧ p%17=(coord k).2 := by
    constructor
    · intro eq; exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    · rintro ⟨u,v⟩; exact Prod.ext u v
  rw [coordEq]
  simp only [Prod.mk.injEq]
  omega

theorem triple_in_catalogue {n a b k : Nat} (large : 15≤n) (av : a<81) (bv : b<81)
    (kv : k<225) (ab : a<b) (bk : b<k) {F : Finset (Finset (Nat × Nat))} (pack : IsPacking n F)
    (local : ∀ x<15, ∀ y<15, defect (n:=n) F (x,y) ↔
      (x,y)=coord a ∨ (x,y)=coord b ∨ (x,y)=coord k) :
    PentominoTripleTable.listed a b k=true := by
  have legal : (k<81 ∧ b<k) ∨ (81≤k ∧ PentominoNinePairTable.accepted a b=true) := by
    by_cases inner : k<81
    · exact Or.inl ⟨inner,bk⟩
    · right
      refine ⟨by omega,nine_pair_admitted large av bv ab pack ?_⟩
      intro x hx y hy
      rw [local x (by omega) y (by omega)]
      have unequal : (x,y)≠coord k := by
        intro same
        have here : (coord k).1<9 ∧ (coord k).2<9 := by rw [←same]; exact ⟨hx,hy⟩
        exact inner ((inner_iff kv).mp here)
      simp only [unequal,or_false]
      simp [coord,av,bv]
  rcases PentominoTripleTable.listed_or_refuted av bv ab kv legal with accepted|bad
  · exact accepted
  · exfalso
    apply fixed_profile_refutation (d:=15) (used:=PentominoTripleTable.marked a b k) large (by decide) pack
      (nodes:=PentominoTripleTable.node) (fuel:=53) (start:=PentominoTripleTable.root a b k)
    · intro p required
      have bounds : p/17<15 ∧ p%17<15 := by simpa [demand] using required
      exact (three_marked av bv kv p).trans (local _ bounds.1 _ bounds.2).symm
    · intro p hit
      have place := (three_marked av bv kv p).mp hit
      change decide (p/17<15 ∧ p%17<15)=true
      apply decide_eq_true
      rcases place with eq|eq|eq
      · simpa only [←eq] using PentominoTripleTable.all_positions (⟨a,by omega⟩ : Fin 225)
      · simpa only [←eq] using PentominoTripleTable.all_positions (⟨b,by omega⟩ : Fin 225)
      · simpa only [←eq] using PentominoTripleTable.all_positions (⟨k,kv⟩ : Fin 225)
    · exact bad

end PentominoDoublePhysical
#print axioms PentominoDoublePhysical.three_marked
#print axioms PentominoDoublePhysical.triple_in_catalogue
