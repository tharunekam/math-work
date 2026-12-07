prelude
import Init.Omega
import CoreWindowCharging
import FlipTransfer

namespace Rule30PulseRecords
open Rule30WindowSum (total)
open Rule30SharpFlipTransfer (bit)

def Anti (f : Nat → Nat → Bool) : Prop :=
  ∀ i j, f i (j+2^i) = !(f i j)

private theorem two_pow (n : Nat) : 2^(n+1) = 2^n+2^n := by
  rw [Nat.pow_succ]
  omega

theorem earlier_period (f : Nat → Nat → Bool) (anti : Anti f) (m i : Nat) (hi : i<m)
    (j : Nat) : f i (j+2^m) = f i j := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [two_pow, ←Nat.add_assoc]
    by_cases e : i=m
    · subst i
      rw [anti,anti]
      cases f m j <;> rfl
    · have h : i<m := by omega
      rw [ih h,ih h]

/-- Every choice of the first m record bits is realized among any 2^m consecutive sites. -/
theorem all_patterns (f : Nat → Nat → Bool) (anti : Anti f) (start m : Nat)
    (bits : Nat → Bool) : ∃ j, j < 2^m ∧ ∀ i, i<m → f i (start+j)=bits i := by
  induction m with
  | zero => exact ⟨0,by decide,fun _ h => by omega⟩
  | succ m ih =>
    obtain ⟨j,hj,old⟩ := ih
    by_cases agree : f m (start+j)=bits m
    · refine ⟨j,?_,?_⟩
      · rw [two_pow]; omega
      · intro i h
        by_cases e : i=m
        · simpa [e] using agree
        · exact old i (by omega)
    · refine ⟨j+2^m,?_,?_⟩
      · rw [two_pow]; omega
      · intro i h
        rw [←Nat.add_assoc]
        by_cases e : i=m
        · subst i
          rw [anti]
          cases he : f m (start+j) <;> cases hb : bits m <;> simp_all
        · rw [earlier_period f anti m i (by omega)]
          exact old i (by omega)

private theorem split (f : Nat → Nat) (l r : Nat) :
    total f (l+r) = total f l + total (fun i=>f (l+i)) r := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [show l+(r+1)=(l+r)+1 by omega,total,ih,total]
    omega

private theorem complementary (f h : Nat → Nat) (n : Nat)
    (match_ : ∀ i, f i+h i=1) : total f n + total h n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e:=match_ n
    simp only [total]
    omega

theorem one_record (f : Nat → Nat → Bool) (anti : Anti f) (m i : Nat) (hi : i<m)
    (start : Nat) : total (fun j=>bit (f i (start+j))) (2^m) = 2^(m-1) := by
  induction m generalizing start with
  | zero => omega
  | succ m ih =>
    rw [two_pow,split]
    by_cases e : i=m
    · subst i
      apply complementary
      intro j
      rw [show start+(2^m+j)=(start+j)+2^m by omega,anti]
      cases f m (start+j) <;> rfl
    · have below : i<m := by omega
      have second := ih below (start+2^m)
      rw [ih below start]
      simp only [Nat.add_assoc] at second
      rw [second]
      have hm : 0<m := by omega
      cases m with
      | zero => omega
      | succ m => exact (two_pow m).symm

end Rule30PulseRecords
#print axioms Rule30PulseRecords.earlier_period
#print axioms Rule30PulseRecords.all_patterns
#print axioms Rule30PulseRecords.one_record
