prelude
import RamseyTwinForest
import Init.Data.Fin.Basic

namespace Erdos77AdaptiveTwins

abbrev Digit := Fin 5

def fiveEdge (i j : Digit) : Bool :=
  let d:=max i.val j.val-min i.val j.val
  decide (d=1 ∨ d=4)

def sumFive (f : Digit→Nat) := f 0+f 1+f 2+f 3+f 4

def Word : Nat→Type
  | 0 => Unit
  | m+1 => Digit × Word m

def wordEdge : (m : Nat) → Word m→Word m→Bool
  | 0,_,_ => false
  | m+1,x,y => if x.1=y.1 then wordEdge m x.2 y.2 else fiveEdge x.1 y.1

def wordCount : (m : Nat) → (Word m→Bool) → Nat
  | 0,s => if s () then 1 else 0
  | m+1,s => sumFive (fun a => wordCount m (fun y => s (a,y)))

theorem word_order (m : Nat) : wordCount m (fun _ => true)=5^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [wordCount,sumFive,ih,Nat.pow_succ];omega

private def bit (v : Bool) : Nat := if v then 1 else 0

private theorem five_checked : ∀ a b c d e col : Bool,
    (a=true → b=true → true=col) → (a=true → c=true → false=col) →
    (a=true → d=true → false=col) → (a=true → e=true → true=col) →
    (b=true → c=true → true=col) → (b=true → d=true → false=col) →
    (b=true → e=true → false=col) → (c=true → d=true → true=col) →
    (c=true → e=true → false=col) → (d=true → e=true → true=col) →
    bit a+bit b+bit c+bit d+bit e≤2 := by
  intro a b c d e color
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases color <;> simp [bit]

private theorem five_cap (p : Digit→Bool) (c : Bool) (mono : Clique fiveEdge c p) :
    sumFive (fun i => bit (p i))≤2 :=
  five_checked _ _ _ _ _ _ (mono 0 1 (by decide)) (mono 0 2 (by decide))
    (mono 0 3 (by decide)) (mono 0 4 (by decide)) (mono 1 2 (by decide))
    (mono 1 3 (by decide)) (mono 1 4 (by decide)) (mono 2 3 (by decide))
    (mono 2 4 (by decide)) (mono 3 4 (by decide))

private theorem empty_word (m : Nat) (s : Word m→Bool) (off : ∀v,s v=false) : wordCount m s=0 := by
  induction m with
  | zero => simp [wordCount,off ()]
  | succ m ih =>
    have h (u : Digit) : wordCount m (fun v => s (u,v))=0:=ih _ (fun v => off (u,v))
    simp [wordCount,sumFive,h]

theorem word_clique_cap (m : Nat) (c : Bool) (s : Word m→Bool) (mono : Clique (wordEdge m) c s) :
    wordCount m s≤2^m := by
  classical
  induction m with
  | zero => unfold wordCount; cases s ();decide;decide
  | succ m ih =>
    let p : Digit→Bool:=fun a => decide (∃v,s (a,v)=true)
    have supported (a : Digit) (h:p a=true) : ∃v,s (a,v)=true := of_decide_eq_true h
    have proj : Clique fiveEdge c p := by
      intro a b ne pa pb
      obtain ⟨u,hit⟩:=supported a pa
      obtain ⟨v,hat⟩:=supported b pb
      have diff:(a,u)≠(b,v):=fun h => ne (congrArg Prod.fst h)
      have eq:=mono (a,u) (b,v) diff hit hat
      simpa [wordEdge,ne] using eq
    have one (a : Digit) : wordCount m (fun v => s (a,v))≤bit (p a)*2^m := by
      cases e:p a with
      | false =>
        have off (v : Word m) : s (a,v)=false := by
          cases h:s (a,v) with
          | false => rfl
          | true =>
            have yes:p a=true:=decide_eq_true (show ∃v,s (a,v)=true from ⟨v,h⟩)
            simp [e] at yes
        rw [empty_word m _ off];exact Nat.zero_le _
      | true =>
        have cap:=ih (fun v => s (a,v)) (by
          intro u v ne su sv
          have diff:(a,u)≠(a,v):=fun h => ne (congrArg Prod.snd h)
          simpa [wordEdge] using mono (a,u) (a,v) diff su sv)
        simpa [bit] using cap
    have total:=five_cap p c proj
    have summed:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (one 0) (one 1)) (one 2)) (one 3)) (one 4)
    change wordCount (m+1) s≤_ at summed
    have scaled:=Nat.mul_le_mul_right (2^m) total
    simp only [sumFive,Nat.add_mul] at scaled
    rw [Nat.pow_succ]
    exact Nat.le_trans summed (by simpa only [Nat.mul_comm 2] using scaled)

/-- A direct integer lower bound on the ratio of 5^m to 4^m. -/
theorem power_gap (m : Nat) : (m+4)*4^m≤4*5^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : 4*(m+5)≤5*(m+4) := by omega
    calc
      (m+1+4)*4^(m+1)=(4*(m+5))*4^m := by
        rw [show m+1+4=m+5 by omega,Nat.pow_succ,Nat.mul_comm (4^m) 4,
          Nat.mul_left_comm (m+5) 4,Nat.mul_assoc 4 (m+5)]
      _ ≤ (5*(m+4))*4^m := Nat.mul_le_mul_right _ h
      _ = 5*((m+4)*4^m) := Nat.mul_assoc _ _ _
      _ ≤ 5*(4*5^m) := Nat.mul_le_mul_left _ ih
      _ = 4*5^(m+1) := by
        rw [Nat.pow_succ,Nat.mul_comm (5^m) 5,Nat.mul_left_comm 5 4]

/-- The explicit five-cycle power beats every adaptive twin descendant
of a fixed n-vertex seed with the same two clique caps. -/
theorem fixed_seed_separation (n m : Nat) (large : 4*n≤m) (T : Nat→Tree) (G : Nat→Nat→Bool)
    (red : GlobalCap n T G true (2^m)) (blue : GlobalCap n T G false (2^m)) :
    sumN n (fun i => leaves (T i))<wordCount m (fun _ => true) := by
  have bound:=finite_seed_order n T G _ _ red blue
  have pair (j : Nat) : (2:Nat)^j*2^j=4^j := by
    rw [←Nat.mul_pow]
  rw [pair] at bound
  rw [word_order]
  have gap:=Nat.le_trans (Nat.mul_le_mul_right (4^m) (show 4*n+4≤m+4 by omega)) (power_gap m)
  have nonzero : 0<(4:Nat)^m := Nat.pow_pos (by decide)
  have expanded:(4*n+4)*4^m=4*(n*4^m)+4*4^m := by
    rw [Nat.add_mul,Nat.mul_assoc]
  rw [expanded] at gap
  omega

end Erdos77AdaptiveTwins

#print axioms Erdos77AdaptiveTwins.word_order
#print axioms Erdos77AdaptiveTwins.word_clique_cap
#print axioms Erdos77AdaptiveTwins.power_gap
#print axioms Erdos77AdaptiveTwins.fixed_seed_separation
