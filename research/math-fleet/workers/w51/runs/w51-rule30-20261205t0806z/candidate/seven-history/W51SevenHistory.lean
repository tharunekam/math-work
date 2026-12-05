import Init

/-! Universal seven-tick prediction for the eastern neighbor. Chronological
bits are encoded least-significant first: the two special words are 6 and 70. -/

namespace W51.SevenHistory

def Evolves (s : Nat → Int → Bool) : Prop :=
  ∀ t i, s (t+1) i=xor (s t (i-1)) (s t i || s t (i+1))

private def push (x : Nat) (b : Bool) := 2*x+b.toNat

private theorem first (x : Nat) (b : Bool) : (push x b).testBit 0=b := by
  rw [Nat.testBit_zero]
  cases b <;> simp [push,Bool.toNat,Nat.add_mod]

private theorem later (x : Nat) (b : Bool) (j : Nat) :
    (push x b).testBit (j+1)=x.testBit j := by
  rw [Nat.testBit_succ]
  have h : push x b/2=x := by
    cases b with
    | false => change (2*x+0)/2=x; omega
    | true => change (2*x+1)/2=x; omega
  rw [h]

/-- Encode n consecutive observations, with the earliest bit at position zero. -/
def pack (f : Nat → Bool) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,a => push (pack f k (a+1)) (f a)

theorem packed_value (f : Nat → Bool) (n a j : Nat) (hj : j<n) :
    (pack f n a).testBit j=f (a+j) := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact first _ _
    | succ j => rw [pack,later,ih (a+1) j (by omega),show a+1+j=a+(j+1) by omega]

theorem packed_bound (f : Nat → Bool) (n a : Nat) : pack f n a<2^n := by
  induction n generalizing a with
  | zero => change 0<1; decide
  | succ n ih =>
    have h := ih (a+1)
    rw [pack,push,Nat.pow_succ]
    cases f a with
    | false => change 2*pack f n (a+1)+0<2^n*2; omega
    | true => change 2*pack f n (a+1)+1<2^n*2; omega

/-- Packed eastern recurrence with a prescribed center driver. -/
def east (word initial : Nat) : Nat → Nat
  | 0 => initial
  | k+1 =>
    let x := east word initial k
    push x (word.testBit k) ^^^ (x ||| (x >>> 1))

/-- Only the first n+1 eastern cells and the first n center values can
affect the first eastern bit at time n. -/
theorem transfer (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (n word initial : Nat) (wall : ∀ h, h<n → word.testBit h=s (A+h) c)
    (seed : ∀ j, j≤n → initial.testBit j=s A (c+((j+1 : Nat) : Int))) :
    ∀ k j, j+k≤n → (east word initial k).testBit j=s (A+k) (c+((j+1 : Nat) : Int)) := by
  intro k
  induction k with
  | zero => intro j hj; exact seed j hj
  | succ k ih =>
    intro j hj
    let x := east word initial k
    let i := c+((j+1 : Nat) : Int)
    have left : (push x (word.testBit k)).testBit j=s (A+k) (i-1) := by
      cases j with
      | zero =>
        rw [first,wall k (by omega)]
        exact congrArg (s (A+k)) (by dsimp [i]; omega)
      | succ j =>
        rw [later]
        exact (ih j (by omega)).trans (congrArg (s (A+k)) (by dsimp [i]; omega))
    have mid : x.testBit j=s (A+k) i := ih j (by omega)
    have right : x.testBit (1+j)=s (A+k) (i+1) :=
      (ih (1+j) (by omega)).trans (congrArg (s (A+k)) (by dsimp [i]; omega))
    change (push x (word.testBit k) ^^^ (x ||| (x >>> 1))).testBit j=s ((A+k)+1) i
    rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,left,mid,right,update (A+k) i] <;> rfl

private theorem binary_table : ∀ x : Fin 256,
    (east 6 x.val 7).testBit 0=true ∧ (east 70 x.val 7).testBit 0=false := by decide +kernel

private theorem early_wall : ∀ b : Bool, ∀ k : Fin 6,
    (if b then 70 else 6 : Nat).testBit k.val=decide (k.val=1 ∨ k.val=2) := by decide +kernel

/-- In every physical Rule 30 trajectory, vertical readings 0,1,1,0,0,0
force the first eastern bit seven ticks after the start to be the
complement of the seventh center reading. -/
theorem predicts (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (hist : ∀ j, j<6 → s (A+j) c=decide (j=1 ∨ j=2)) :
    s (A+7) (c+1)=(!(s (A+6) c)) := by
  let b := s (A+6) c
  let w : Nat := if b then 70 else 6
  let f (j : Nat) := s A (c+((j+1 : Nat) : Int))
  let x := pack f 8 0
  have hw (j : Nat) (h : j<7) : w.testBit j=s (A+j) c := by
    by_cases earlier : j<6
    · exact (early_wall b ⟨j,earlier⟩).trans (hist j earlier).symm
    · obtain rfl : j=6 := by omega
      change (if b then 70 else 6 : Nat).testBit 6=b
      cases b <;> decide
  have hs (j : Nat) (hj : j≤7) : x.testBit j=f j := by
    simpa only [Nat.zero_add] using packed_value f 8 0 j (by omega)
  have result := transfer s update A c 7 w x hw hs 7 0 (by decide)
  have facts := binary_table ⟨x,packed_bound f 8 0⟩
  change (east w x 7).testBit 0=s (A+7) (c+1) at result
  change s (A+7) (c+1)=(!b)
  cases h : b with
  | false => exact result.symm.trans (by simpa [w,h] using facts.1)
  | true => exact result.symm.trans (by simpa [w,h] using facts.2)

#print axioms pack
#print axioms packed_value
#print axioms packed_bound
#print axioms east
#print axioms transfer
#print axioms predicts
end W51.SevenHistory
