import Boundary54Close
import Canonical231To84

/-! Sharp 232-point obstruction with 47 translations and their reverses on the registered board. -/
namespace Green17Boundary54
open Green17Tight139

theorem at_left (f : Nat → Bool) (m : Original278 f) (s : Nat) (fit : s+232≤278) :
    ∃ i ∈ positions, f (s+i)=true := by
  by_contra no
  apply no_model (fun i => f (s+i))
  constructor
  · intro a d dp bound x y z
    apply m.free (s+a) d dp (by omega) x
    · simpa only [Nat.add_assoc] using y
    · simpa only [Nat.add_assoc] using z
  · intro a d dp bound
    obtain ⟨j,hj,r⟩ := m.hit (s+a) d dp (by omega)
    exact ⟨j,hj,by simpa only [Nat.add_assoc] using r⟩
  · intro i hi
    cases c : f (s+i)
    · rfl
    · exact False.elim (no ⟨i,hi,c⟩)

theorem reflected (f : Nat → Bool) (m : Original278 f) : Original278 (fun i => f (277-i)) where
  free a d pos inside x y z := by
    apply m.free (277-(a+2*d)) d pos (by omega) z
    · simpa only [show 277-(a+2*d)+d=277-(a+d) by omega] using y
    · simpa only [show 277-(a+2*d)+2*d=277-a by omega] using x
  hit a d pos inside := by
    obtain ⟨j,lt,red⟩ := m.hit (277-(a+16*d)) d pos (by omega)
    have bound := Nat.mul_le_mul_right d (show j≤16 by omega)
    have sub := Nat.sub_mul 16 j d
    refine ⟨16-j,by omega,?_⟩
    simpa only [show 277-(a+(16-j)*d)=277-(a+16*d)+j*d by omega] using red

theorem original_both (r : Fin 278 → Bool) (hr : Green17Dyadic.RedFree r)
    (hb : Green17Dyadic.BlueFree r) (s : Nat) (fit : s+232≤278) :
    (∃ i ∈ positions, Green17Dyadic.extend139 r (s+i)=true) ∧
    (∃ i ∈ positions, Green17Dyadic.extend139 r (277-(s+i))=true) :=
  ⟨at_left _ (Green17Dyadic.original139 r hr hb) s fit,
   at_left _ (reflected _ (Green17Dyadic.original139 r hr hb)) s fit⟩

def witnessRed : Nat := 41139221661842220206235637144966644998268548066793665067680793088
def witnessBlue : Nat := 3450832034173620051497171695501367759580556217537126483916194431106559
theorem failure_at_231 : ∃ f : Nat → Bool,
    Green17Long69.Coloring 231 f ∧ (∀ i∈positions, f i=false) := by
  let f : Nat → Bool := fun i => witnessRed.testBit i
  have clean : Green17BitWitness.cleared witnessRed 2 (231/2)=true := by decide +kernel
  have blue : Green17BitWitness.cleared witnessBlue 16 (231/16)=true := by decide +kernel
  have covers : Green17BitWitness.cover witnessRed witnessBlue 231=true := by decide +kernel
  have fixed : positions.all (fun i => !(witnessRed.testBit i))=true := by decide +kernel
  refine ⟨f,⟨Green17BitWitness.free witnessRed 231 clean,Green17BitWitness.hit witnessRed witnessBlue 231 covers blue⟩,?_⟩
  intro i hi
  have v := List.all_eq_true.mp fixed i hi
  simpa [f] using v

#print axioms original_both
#print axioms failure_at_231
end Green17Boundary54
