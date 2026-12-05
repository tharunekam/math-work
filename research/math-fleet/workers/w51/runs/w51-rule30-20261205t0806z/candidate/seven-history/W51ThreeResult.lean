import W51ThreePhysical
import W51ThreeDeadline
import W51ThreePages

/-! The computed pages discharge the finite hypotheses of the physical
classification and the exact all-column deadline. -/

namespace W51.ThreeResult

open W51.ThreeWitness W51.ThreePhysical W51.Word13

/-- The first age by which every nonforcing fourteen-letter history has
two distinct eastern triples, at any spatial columns in the singleton. -/
theorem least_deadline (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0)) (update : Evolves s)
    (T : Nat) : CompleteAt s T ↔ 3934≤T :=
  W51.ThreeDeadline.sharp s start update W51.ThreePages.all_pages T

/-- The two universal forcing words of length fourteen, as a complete
singleton classification inside the smallest sufficient time window. -/
theorem exactly_fourteen (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0)) (update : Evolves s)
    (w : Nat) (hw : w<16384) :
    (∃ z, ∀ A c, A+14≤3934 → History s w A c → read s (A+14) c=z) ↔ w=12 ∨ w=8204 :=
  classification s start update W51.ThreePages.all_pages w hw

/-- Any shorter chronological word occurs with two distinct subsequent
eastern triples in the singleton by the same deadline. -/
theorem no_shorter (s : Nat → Int → Bool) (start : ∀ x, s 0 x=decide (x=0)) (update : Evolves s)
    (n w : Nat) (hn : n<14) (hw : w<2^n) :
    ∃ (A B : Nat) (c d : Int), A+n≤3934 ∧ B+n≤3934 ∧
      (∀ j, j<n → s (A+j) c=w.testBit j) ∧ (∀ j, j<n → s (B+j) d=w.testBit j) ∧
      read s (A+n) c≠read s (B+n) d := by
  let k := 14-n
  let v := 2^k*w+1
  have hk : 0<k := by dsimp [k]; omega
  have wide : 2≤2^k := Nat.pow_le_pow_right Nat.zero_lt_two (show 1≤k by omega)
  have small : v<16384 := calc
    v < 2^k*(w+1) := by dsimp [v]; rw [Nat.mul_succ]; omega
    _ ≤ 2^k*2^n := Nat.mul_le_mul_left _ (by omega)
    _ = 2^(k+n) := (Nat.pow_add 2 k n).symm
    _ = 2^14 := congrArg (fun e : Nat => (2 : Nat)^e) (by dsimp [k]; omega)
    _ = 16384 := by decide
  have first : v.testBit 0=true := by
    change (2^k*w+1).testBit 0=true
    simp only [Nat.testBit_two_pow_mul_add w (show 1<2^k by omega) 0,if_pos hk] <;> decide
  have n0 : v≠12 := fun e => (by decide : (12 : Nat).testBit 0≠true) (e ▸ first)
  have n1 : v≠8204 := fun e => (by decide : (8204 : Nat).testBit 0≠true) (e ▸ first)
  have suffix (a : Nat) (c : Int) (h : History s v a c) (j : Nat) (hj : j<n) :
      s (a+k+j) c=w.testBit j := by
    have word := h (k+j) (by dsimp [k]; omega)
    rw [show a+k+j=a+(k+j) by omega,word]
    change (2^k*w+1).testBit (k+j)=_
    rw [Nat.testBit_two_pow_mul_add w (show 1<2^k by omega),if_neg (by omega),
      show k+j-k=j by omega]
  obtain ⟨a,b,c,d,ha,hb,wa,wb,ne⟩ := coverage s start update W51.ThreePages.all_pages 3934 (by decide) v small n0 n1
  have shift (a : Nat) : a+k+n=a+14 := by dsimp [k]; omega
  exact ⟨a+k,b+k,c,d,by rw [shift]; exact ha,by rw [shift]; exact hb,
    suffix a c wa,suffix b d wb,by rw [shift,shift]; exact ne⟩

#print axioms no_shorter
#print axioms least_deadline
#print axioms exactly_fourteen
end W51.ThreeResult
