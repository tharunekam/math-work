import ConstructedPacking
import StripeCover
namespace Green14Packed.Sweep.Iteration

def rowInterval (p w lo n : Nat) := lowMask n <<< (p*w+lo)

theorem interval_hit {p w lo n q l : Nat} (hl : l<w) (bound : lo+n≤w)
    (hit : (rowInterval p w lo n).testBit (q*w+l) = true) :
    q=p ∧ lo≤l ∧ l<lo+n := by
  rw [rowInterval, Nat.testBit_shiftLeft, Bool.and_eq_true] at hit
  obtain ⟨lower, range⟩ := hit
  have lower : p*w+lo ≤ q*w+l := of_decide_eq_true lower
  have upper : q*w+l-(p*w+lo)<n := by
    simpa only [lowMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using range
  have eq : q=p := by
    by_cases h : q<p
    · have step := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at step
      omega
    · by_cases g : p<q
      · have step := Nat.mul_le_mul_right w (Nat.succ_le_of_lt g)
        rw [Nat.succ_mul] at step
        omega
      · omega
  subst q
  exact ⟨rfl,by omega,by omega⟩

def Shape.marks (w lo : Nat) (v : Bool) : Shape → Nat
  | .leaf => 0
  | .split p t f =>
    let mid := lo+t.width
    let head := if v then rowInterval p.val w lo t.width else rowInterval p.val w mid f.width
    head ||| t.marks w lo v ||| f.marks w mid v

theorem Shape.marks_sound (w : Nat) (v : Bool) (tree : Shape) (lo q l : Nat) (hl : l<w)
    (bound : lo+tree.width≤w) (hit : (tree.marks w lo v).testBit (q*w+l)=true) :
    lo≤l ∧ l<lo+tree.width ∧ q<218 ∧ (∀ c : Nat → Bool, l=lo+tree.rank c → c q=v) := by
  induction tree generalizing lo with
  | leaf => simp [marks] at hit
  | split p t f it ir =>
    simp only [width] at bound ⊢
    simp only [marks, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with (head|left)|right
    · cases v with
      | true =>
        have hh := interval_hit hl (show lo+t.width≤w by omega) head
        obtain ⟨h,lower,upper⟩ := hh
        refine ⟨by omega,by omega,h ▸ p.isLt,?_⟩
        intro c same
        cases value : c p.val with
        | true => simpa [h] using value
        | false => simp [rank,value] at same; omega
      | false =>
        have hh := interval_hit hl (show (lo+t.width)+f.width≤w by omega) head
        obtain ⟨h,lower,upper⟩ := hh
        refine ⟨by omega,by omega,h ▸ p.isLt,?_⟩
        intro c same
        cases value : c p.val with
        | false => simpa [h] using value
        | true => have ht := t.rank_lt c; simp [rank,value] at same; omega
    · obtain ⟨lower,upper,hq,hc⟩ := it lo (by omega) left
      refine ⟨by omega,by omega,hq,?_⟩
      intro c same
      cases value : c p.val with
      | true => apply hc c; simpa [rank,value] using same
      | false => simp [rank,value] at same; omega
    · obtain ⟨lower,upper,hq,hc⟩ := ir (lo+t.width) (by omega) right
      refine ⟨by omega,by omega,hq,?_⟩
      intro c same
      cases value : c p.val with
      | true => have ht := t.rank_lt c; simp [rank,value] at same; omega
      | false => apply hc c; simpa [rank,value,Nat.add_assoc] using same

def Shape.scatter (tree : Shape) (s : State) : State :=
  ⟨s.red ||| tree.marks tree.width 0 true,s.blue ||| tree.marks tree.width 0 false,s.alive⟩

theorem Shape.scatter_realizes {c : Nat → Bool} (tree : Shape) (s : State)
    (real : uniform tree.width c s) : Realizes tree.width (tree.rank c) c (tree.scatter s) := by
  have hl := tree.rank_lt c
  obtain ⟨red,blue,alive⟩ := real _ hl
  have extra (v : Bool) : PlaneSound tree.width (tree.rank c) c (tree.marks tree.width 0 v) v := by
    intro q hit
    have h := tree.marks_sound tree.width v 0 q (tree.rank c) hl (by omega) hit
    exact ⟨h.2.2.1,h.2.2.2 c (by omega)⟩
  exact ⟨plane_or red (extra true), plane_or blue (extra false),alive⟩
#print axioms Shape.scatter_realizes
end Green14Packed.Sweep.Iteration
