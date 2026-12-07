prelude
import FullWindow

namespace Rule30WindowLinear

open Rule30WindowDefect (impulse)
open Rule30ImpulseRank (image charge)
open Rule30Flux16 (mask)
open Rule30PairFlux (total)

private theorem finite_tick : ∀ a t : Fin 16, ∀ d : Bool,
    (image (charge (a.val+1) d)).testBit ((t.val+1)%8)=
      (((image (charge a.val d)).testBit (t.val%8) ^^
        (image (charge (a.val+1) d)).testBit (t.val%8)) ^^
        (image (charge (a.val+2) d)).testBit (t.val%8)) := by
  decide +kernel

theorem impulse_tick (a t : Nat) (d : Bool) :
    mask (a+1) (impulse d) (t+1)=
      ((mask a (impulse d) t ^^ mask (a+1) (impulse d) t) ^^ mask (a+2) (impulse d) t) := by
  simp only [Rule30ImpulseRank.impulse_image]
  have q:=finite_tick ⟨a%16,Nat.mod_lt _ (by decide)⟩ ⟨t%16,Nat.mod_lt _ (by decide)⟩ d
  simpa only [charge,Nat.mod_add_mod,Nat.mod_mod,
    show (t%16)%8=t%8 by omega,
    show (t%16+1)%8=(t+1)%8 by omega] using q

private theorem braid (x y z v : Bool) : ((x ^^ y) ^^ (z ^^ v))=((x ^^ z) ^^ (y ^^ v)) := by
  cases x <;> cases y <;> cases z <;> cases v <;> rfl

private theorem total_xor (f g : Nat → Bool) (n : Nat) :
    total (fun j => f j ^^ g j) n=(total f n ^^ total g n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; exact braid _ _ _ _

/-- For each true start age, the complete cyclic Green field evolves in its phase
coordinate by the three-neighbor linear Rule 150, despite the nonlinear physical dynamics. -/
theorem actual_tick (T h t : Nat) :
    Rule30FullWindow.pairs T (h+1) (t+1) =
    ((Rule30FullWindow.pairs T h t ^^ Rule30FullWindow.pairs T (h+1) t) ^^
      Rule30FullWindow.pairs T (h+2) t) := by
  let F a b j:=mask (a+j) (impulse (Rule30FullWindow.changes T j)) b
  have representation (a b : Nat) :
    Rule30FullWindow.pairs T a b=total (F a b) (Rule30FullWindow.width T) :=
    (Rule30FullWindow.whole T a b).trans (Rule30ImpulseRank.all_impulses _ _ _ _).symm
  have law (j : Nat) : F (h+1) (t+1) j=((F h t j ^^ F (h+1) t j) ^^ F (h+2) t j) := by
    dsimp [F]
    rw [show h+1+j=h+j+1 by omega,show h+2+j=h+j+2 by omega,impulse_tick]
  simp only [representation]
  rw [Rule30PairFlux.total_congr_before _ _ _ (fun j _=>law j),total_xor,total_xor]

end Rule30WindowLinear
#print axioms Rule30WindowLinear.impulse_tick
#print axioms Rule30WindowLinear.actual_tick
