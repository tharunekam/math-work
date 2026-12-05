import HighMask

namespace AdjacentMoments

def markCount : List Bool → Nat
  | [] => 0
  | false :: bs => markCount bs
  | true :: bs => markCount bs + 1

def exponentSum : Nat → List Bool → Nat
  | _, [] => 0
  | k, false :: bs => exponentSum (k+1) bs
  | k, true :: bs => k + exponentSum (k+1) bs

def rising (d : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => rising d n * (d+n)

theorem complete_high_monomial (bs : List Bool) (q : State) (d k : Nat) :
    2^(exponentSum k bs)*rising d (markCount bs)*q (d+markCount bs) ≤
      applyBits q k bs d := by
  induction bs generalizing q k with
  | nil => simp [exponentSum,markCount,rising,applyBits]
  | cons bit bs ih =>
    cases bit with
    | false => exact ih q (k+1)
    | true =>
      let c := markCount bs
      let M := 2^(exponentSum (k+1) bs)*rising d c
      have sub : (d+c)*2^k*q (d+c+1) ≤ insertWeight q k (d+c) := by
        simp only [insertWeight]
        omega
      calc
        _ = M*((d+c)*2^k*q (d+c+1)) := by
          simp only [exponentSum,markCount,rising,Nat.pow_add]
          dsimp [M,c]
          grind
        _ ≤ M*insertWeight q k (d+c) := Nat.mul_le_mul_left _ sub
        _ ≤ applyBits q k (true::bs) d := ih (insertWeight q k) (k+1)

theorem word_unique_of_length (u v : List Bool) (hlen : u.length=v.length)
    (hword : localMask u=localMask v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons b bs ih =>
    cases v with
    | nil => simp at hlen
    | cons c cs =>
      have hlen' : bs.length=cs.length := by simpa using hlen
      cases b <;> cases c <;> simp only [localMask] at hword
      · exact congrArg (List.cons false) (ih cs hlen' (by omega))
      · omega
      · omega
      · exact congrArg (List.cons true) (ih cs hlen' (by omega))

theorem mask_all_true (n : Nat) : localMask (List.replicate n true)+1=2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.replicate_succ,localMask,Nat.pow_succ]
    omega

theorem forced_word_shape (n : Nat) (bs : List Bool) (h : bs.length=n+2)
    (hm : localMask bs=2^(n+2)-3) : bs=true::false::List.replicate n true := by
  apply word_unique_of_length bs _ (by simpa using h)
  simp only [localMask]
  have il := mask_all_true n
  rw [Nat.pow_succ, Nat.pow_succ] at hm
  omega

#print axioms complete_high_monomial
#print axioms forced_word_shape
end AdjacentMoments
