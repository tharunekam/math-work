import FleetHelpers.SixColorEncoding
import FleetHelpers.IncompletePattern

namespace FleetHelpers.SixMaximalPattern

open FleetHelpers.SixColorMasks FleetHelpers.SixColorEncoding FleetHelpers.IncompletePattern
abbrev C := Fin 6

/-- The encoding reads every repeated slot of a pattern whose unique
omitted matching has been numbered 01, 23, 45. -/
theorem repeated (p : C → C → C → Bool) (four : FourFree p)
    (s12 : ∀ i j k,p i j k=p j i k) (s23 : ∀ i j k,p i j k=p i k j)
    (paired : ∀ i j : C,hole p i j=1 ↔ i≠j ∧ i.val/2=j.val/2) (i j : C) :
    out (Encode p) i.val j.val = p i i j := by
  apply out_eq
  · intro i j eq
    by_cases ij : i=j
    · subst j
      exact no_loop four i
    · have miss := (paired i j).2 ⟨ij,eq⟩
      cases a : p i i j <;> cases b : p j j i <;> simp_all [hole,bit]
  · intro i j sep
    have ne : i≠j := by rintro rfl; exact sep rfl
    have no : hole p i j≠1 := fun h => sep ((paired i j).1 h).2
    have anti := reciprocal four s12 s23 i j
    cases a : p i i j <;> cases b : p j j i <;> simp_all [hole,bit]

/-- Any admitted face of the original pattern belongs to the maximal
source-free completion of the encoded direction word. -/
theorem below (p : C → C → C → Bool) (four : FourFree p)
    (s12 : ∀ i j k,p i j k=p j i k) (s23 : ∀ i j k,p i j k=p i k j)
    (paired : ∀ i j : C,hole p i j=1 ↔ i≠j ∧ i.val/2=j.val/2) (i j k : C)
    (yes : p i j k=true) : allowed (Encode p) i.val j.val k.val=true := by
  have re := repeated p four s12 s23 paired
  by_cases ij : i=j
  · subst j
    simpa [allowed,re] using yes
  have ijv : i.val≠j.val := fun e => ij (Fin.ext e)
  by_cases ik : i=k
  · subst k
    rw [s23 i j i] at yes
    simpa [allowed,ijv,re] using yes
  have ikv : i.val≠k.val := fun e => ik (Fin.ext e)
  by_cases jk : j=k
  · subst k
    rw [s12 i j j,s23 j i j] at yes
    simpa [allowed,ijv,re] using yes
  have jkv : j.val≠k.val := fun e => jk (Fin.ext e)
  have ai := no_source four i j k
  have aj := no_source four j i k
  have ak := no_source four k i j
  rw [s12 j i k] at aj
  rw [s12 k i j,s23 i k j] at ak
  simp only [yes,Bool.true_and] at ai aj ak
  simp [allowed,ijv,ikv,jkv,re,ai,aj,ak]

#print axioms repeated
#print axioms below
end FleetHelpers.SixMaximalPattern
