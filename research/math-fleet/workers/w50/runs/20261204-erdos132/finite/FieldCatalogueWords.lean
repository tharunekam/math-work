import CoverageCore
import CoverageCatalogue
import ReflectedGramCore

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage (packed)
open Erdos132.Coverage.Catalogue (Id codes)

/-- The coverage theorem uses base four, while Gram certificates use three
bits per edge. Both put the first upper-triangular edge in the low digit. -/
def repack : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, code => code%4+8*repack k (code/4)

def word (n : Nat) (j : Id) : Nat := repack (n*(n-1)/2) (codes j)

def agrees (n : Nat) (j : Id) : Bool :=
  decide (∀ i k : Fin n, i<k →
    Erdos132.ReflectedPattern.digit n (word n j) i.val k.val%4=(packed n (codes j) i k).val)

def Listed (n : Nat) (j : Id) : Prop :=
  (n=6 ∧ 5359≤j.val ∧ j.val≤5469) ∨ (n=7 ∧ 5471≤j.val ∧ j.val≤5506) ∨
  (n=8 ∧ 5507≤j.val ∧ j.val≤5520) ∨ (n=9 ∧ 5521≤j.val ∧ j.val≤5524)

set_option maxHeartbeats 15000000
set_option maxRecDepth 100000

private theorem six (i : Fin 111) : agrees 6 ⟨5359+i.val,by omega⟩=true := by
  have all : ∀ i : Fin 111, agrees 6 ⟨5359+i.val,by omega⟩=true := by decide +kernel
  exact all i
private theorem seven (i : Fin 36) : agrees 7 ⟨5471+i.val,by omega⟩=true := by
  have all : ∀ i : Fin 36, agrees 7 ⟨5471+i.val,by omega⟩=true := by decide +kernel
  exact all i
private theorem eight (i : Fin 14) : agrees 8 ⟨5507+i.val,by omega⟩=true := by
  have all : ∀ i : Fin 14, agrees 8 ⟨5507+i.val,by omega⟩=true := by decide +kernel
  exact all i
private theorem nine (i : Fin 4) : agrees 9 ⟨5521+i.val,by omega⟩=true := by
  have all : ∀ i : Fin 4, agrees 9 ⟨5521+i.val,by omega⟩=true := by decide +kernel
  exact all i

theorem correct {n : Nat} {j : Id} (listed : Listed n j) : agrees n j=true := by
  rcases listed with ⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩
  · have eq : (⟨5359+(j.val-5359),by omega⟩ : Id)=j := Fin.ext (by
      change 5359+(j.val-5359)=j.val
      omega)
    exact eq ▸ six ⟨j.val-5359,by omega⟩
  · have eq : (⟨5471+(j.val-5471),by omega⟩ : Id)=j := Fin.ext (by
      change 5471+(j.val-5471)=j.val
      omega)
    exact eq ▸ seven ⟨j.val-5471,by omega⟩
  · have eq : (⟨5507+(j.val-5507),by omega⟩ : Id)=j := Fin.ext (by
      change 5507+(j.val-5507)=j.val
      omega)
    exact eq ▸ eight ⟨j.val-5507,by omega⟩
  · have eq : (⟨5521+(j.val-5521),by omega⟩ : Id)=j := Fin.ext (by
      change 5521+(j.val-5521)=j.val
      omega)
    exact eq ▸ nine ⟨j.val-5521,by omega⟩

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.correct
