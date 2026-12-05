import TripleMasks
import SplitPins

namespace Green14Packed.Sweep.RowExclusions
open Green14Packed.Sweep.Iteration

def graphFromPins : List (Fin 218 × Bool) → Nat → Nat
  | [], _ => 0
  | (x,true)::xs, p => fixRed (graphFromPins xs) x.val p
  | (_,false)::xs, p => graphFromPins xs p

def blueFromPins : List (Fin 218 × Bool) → Nat
  | [] => 0
  | (_,true)::xs => blueFromPins xs
  | (x,false)::xs => (1 <<< x.val) ||| blueFromPins xs

theorem graphFromPins_sound {c : Nat → Bool} (nr : NoRedTriples c)
    (pins : List (Fin 218 × Bool)) (colors : agrees c pins) :
    ∀ p q, (graphFromPins pins p).testBit q = true → Incompatible c p q := by
  induction pins with
  | nil => intro p q bit; simp [graphFromPins] at bit
  | cons pv tail ih =>
    rcases pv with ⟨x,v⟩
    have rest : agrees c tail := fun pc h => colors pc (List.mem_cons_of_mem _ h)
    cases v with
    | false => exact ih rest
    | true =>
      have red : c x.val = true := colors (x,true) (by simp)
      exact fun p q bit => fixRed_sound nr (ih rest) red p q bit

theorem blueFromPins_sound {c : Nat → Bool} (pins : List (Fin 218 × Bool))
    (colors : agrees c pins) : ∀ q, (blueFromPins pins).testBit q = true → c q = false := by
  induction pins with
  | nil => intro q bit; simp [blueFromPins] at bit
  | cons pv tail ih =>
    rcases pv with ⟨x,v⟩
    have rest : agrees c tail := fun pc h => colors pc (List.mem_cons_of_mem _ h)
    cases v with
    | true => exact ih rest
    | false =>
      intro q bit
      rw [blueFromPins, Nat.testBit_or, Bool.or_eq_true] at bit
      rcases bit with hit | old
      · have same : x.val=q := by simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm] using hit
        rw [←same]
        exact colors (x,false) (by simp)
      · exact ih rest q old

#print axioms graphFromPins_sound
#print axioms blueFromPins_sound
end Green14Packed.Sweep.RowExclusions
