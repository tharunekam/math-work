prelude
import ConcreteStrips
import Init.Omega

namespace Rule30WindowDefect
open Rule30PairFlux
open Rule30Flux16 (mask)

def wrap (f : Word) (s : Nat) := f (s%16)
def impulse (d : Bool) (s : Nat) := d && decide (s%16=15)

private theorem swap (p q r s : Bool) :
    ((p ^^ q) ^^ (r ^^ s))=((p ^^ r) ^^ (q ^^ s)) := by
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

private theorem total_add (f g : Nat → Bool) (n : Nat) :
    total (fun j => f j ^^ g j) n=(total f n ^^ total g n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; exact swap _ _ _ _

/-- A defect at the last transition contributes its own impulse mask. -/
theorem corrected (A B : Nat → Word) (D : Nat → Bool) (h w t : Nat)
    (source : ∀ j, j<w →
      B j=add (add (diff (A (j+2))) (add (A j) (A (j+1)))) (impulse (D j))) :
    total (fun j => mask (h+j) (B j) t) w=
      ((boundary mask h 0 A t ^^ boundary mask h w A t) ^^
      total (fun j => mask (h+j) (impulse (D j)) t) w) := by
  let C j:=add (diff (A (j+2))) (add (A j) (A (j+1)))
  have p : total (fun j => mask (h+j) (C j) t) w=
      (boundary mask h 0 A t ^^ boundary mask h w A t) :=
    bounded_strip mask Rule30Flux16.linear Rule30Flux16.diff_mask A C h w t (fun _ _ => rfl)
  calc
    _=total (fun j => mask (h+j) (C j) t ^^ mask (h+j) (impulse (D j)) t) w := by
      apply total_congr_before
      intro j hj
      rw [source j hj]
      exact Rule30Flux16.linear (h+j) (C j) (impulse (D j)) t
    _=_ := (total_add _ _ _).trans (congrArg (fun z => z ^^ _) p)

private theorem left_last (a b c v : Bool) :
    (b && c) = (((v ^^ c) ^^ (a ^^ b)) ^^ (v ^^ (a ^^ (b || c)))) := by
  cases a <;> cases b <;> cases c <;> cases v <;> rfl

private theorem left_norm (a b c : Bool) :
    (b && c)=(((a ^^ (b || c)) ^^ c) ^^ (a ^^ b)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem left_source (U : Nat → Word) (j : Nat)
    (evol : ∀ i, i<16 → U (j+2) (i+1)=(U j i ^^ (U (j+1) i || U (j+2) i))) :
    pair (wrap (U (j+1))) (wrap (U (j+2)))=
      add (add (diff (wrap (U (j+2)))) (add (wrap (U j)) (wrap (U (j+1)))))
        (impulse (U (j+2) 0 ^^ U (j+2) 16)) := by
  funext s
  simp only [pair,wrap,add,diff,impulse,Nat.mod_mod]
  rw [show (s+1)%16=((s%16)+1)%16 by omega]
  let i := s%16
  have lim : i<16 := Nat.mod_lt _ (by decide)
  by_cases last : i=15
  · have h : s%16=15 := last
    rw [h]
    have endbit := evol 15 (by decide)
    change (U (j+1) 15 && U (j+2) 15)=
      (((U (j+2) 0 ^^ U (j+2) 15) ^^ (U j 15 ^^ U (j+1) 15)) ^^
      ((U (j+2) 0 ^^ U (j+2) 16) && true))
    rw [Bool.and_true,endbit]
    exact left_last _ _ _ _
  · have past : (i+1)%16=i+1 := Nat.mod_eq_of_lt (by omega)
    have h : s%16≠15 := last
    rw [decide_eq_false h,Bool.and_false,Bool.xor_false]
    change (U (j+1) i && U (j+2) i)=
      ((U (j+2) ((i+1)%16) ^^ U (j+2) i) ^^ (U j i ^^ U (j+1) i))
    rw [past,evol i lim]
    exact left_norm _ _ _

/-- The period-16 strip formula for a completely arbitrary genuine forward window. -/
theorem left_window (U : Nat → Word) (w t : Nat)
    (evol : ∀ j, j<w → ∀ i, i<16 → U (j+2) (i+1)=(U j i ^^ (U (j+1) i || U (j+2) i))) :
    total (fun j => mask (1+j) (pair (wrap (U (j+1))) (wrap (U (j+2)))) t) w =
      ((boundary mask 1 0 (fun j => wrap (U j)) t ^^ boundary mask 1 w (fun j => wrap (U j)) t) ^^
      total (fun j => mask (1+j) (impulse (U (j+2) 0 ^^ U (j+2) 16)) t) w) :=
  corrected (fun j=>wrap (U j)) (fun j=>pair (wrap (U (j+1))) (wrap (U (j+2))))
    (fun j=>U (j+2) 0 ^^ U (j+2) 16) 1 w t (fun j hj => left_source U j (evol j hj))

end Rule30WindowDefect
#print axioms Rule30WindowDefect.corrected
#print axioms Rule30WindowDefect.left_source
#print axioms Rule30WindowDefect.left_window

