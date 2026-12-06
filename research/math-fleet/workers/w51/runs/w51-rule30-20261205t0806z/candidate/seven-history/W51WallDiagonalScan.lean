import W51ForcedHalf

/-! Online diagonal inversion for the zero-driven western half. The
inverse Rule 30 triangle admits a packed prefix-XOR update. Each new
temporal bit requires only the two preceding diagonals. Doubling shifts
recover the whole next diagonal in logarithmically many XOR operations.
Any prefix weight used in the finite mass problems can therefore be
computed while branching on admissible trace bits. -/
namespace W51.WallDiagonalScan

open W51.ForcedHalf

def scan (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => let y := scan x k; y ^^^ (y <<< (2^k))
def diff (x : Nat) := x ^^^ (x <<< 1)

private theorem shifts (x a b : Nat) : (x <<< a) <<< b=x <<< (a+b) := by
  simp only [Nat.shiftLeft_eq,Nat.pow_add,Nat.mul_assoc]

private theorem diff_merge (x h : Nat) : diff (x ^^^ (x <<< h))=diff x ^^^ ((diff x) <<< h) := by
  unfold diff
  rw [Nat.shiftLeft_xor_distrib,Nat.shiftLeft_xor_distrib,shifts,shifts,Nat.add_comm h 1]
  ac_rfl

private theorem cancel (x y z : Nat) : (x ^^^ y) ^^^ (y ^^^ z)=x ^^^ z := by
  rw [Nat.xor_assoc,←Nat.xor_assoc y y z,Nat.xor_self,Nat.zero_xor]

theorem scan_difference (x k : Nat) : diff (scan x k)=x ^^^ (x <<< (2^k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan,diff_merge,ih,Nat.shiftLeft_xor_distrib,shifts,cancel,
      show 2^k+2^k=2^(k+1) by rw [Nat.pow_succ]; omega]

theorem scan_bit (x k i : Nat) (small : i<2^k) :
    (diff (scan x k)).testBit i=x.testBit i := by
  rw [scan_difference,Nat.testBit_xor,Nat.testBit_shiftLeft,
    show decide (i≥2^k)=false by exact decide_eq_false (by omega)]
  simp

private theorem solve_bit {a b c : Bool} (e : xor a b=c) : a=xor b c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem scan_low (x k : Nat) : (scan x k).testBit 0=x.testBit 0 := by
  have e := scan_bit x k 0 (Nat.two_pow_pos _)
  simpa [diff,Nat.testBit_xor,Nat.testBit_shiftLeft] using e

theorem scan_succ (x k j : Nat) (room : j+1<2^k) :
    (scan x k).testBit (j+1)=xor ((scan x k).testBit j) (x.testBit (j+1)) := by
  apply solve_bit
  have e := scan_bit x k (j+1) room
  simpa [diff,Nat.testBit_xor,Nat.testBit_shiftLeft] using e

def input (v : Bool) (p q : Nat) := v.toNat ||| ((p ||| (q <<< 1)) <<< 1)
def advance (t : Nat) (v : Bool) (p q : Nat) :=
  (scan (input v p q) (t.log2+1)) % (2^(t+1))
def frames (b : Nat → Bool) : Nat → Nat × Nat
  | 0 => ((b 0).toNat,0)
  | t+1 =>
    let prev := frames b t
    (advance (t+1) (b (t+1)) prev.1 prev.2,prev.1)

private theorem kept (t x j : Nat) (room : j≤t) :
    (x%2^(t+1)).testBit j=x.testBit j := by
  simp only [Nat.testBit_mod_two_pow,show decide (j<t+1)=true by exact decide_eq_true (by omega),Bool.true_and]

private theorem input_low (v : Bool) (p q : Nat) : (input v p q).testBit 0=v := by
  cases v <;> simp [input,Nat.testBit_or,Nat.testBit_shiftLeft]

private theorem input_succ (v : Bool) (p q j : Nat) :
    (input v p q).testBit (j+1)=(p.testBit j || (q <<< 1).testBit j) := by
  have bv : v.toNat<2^(j+1) := by
    have one : 1<2^(j+1) := Nat.one_lt_two_pow (by omega)
    cases v <;> simp only [Bool.toNat] <;> omega
  simp [input,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow bv]

private theorem advance_low (t : Nat) (v : Bool) (p q : Nat) :
    (advance t v p q).testBit 0=v := by
  rw [advance,kept _ _ _ (by omega),scan_low,input_low]

private theorem advance_succ (t j : Nat) (v : Bool) (p q : Nat) (small : j+1≤t) :
    (advance t v p q).testBit (j+1)=
      xor ((advance t v p q).testBit j) (p.testBit j || (q <<< 1).testBit j) := by
  have bound : t<2^(t.log2+1) := (Nat.log2_lt (show t≠0 by omega)).mp (by omega)
  rw [advance,kept _ _ _ small,kept _ _ _ (by omega),scan_succ _ _ _ (by omega),input_succ]

private theorem solve_physical {a b c : Bool} (e : a=xor b c) : b=xor a c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem diagonal (X : Nat → Nat → Bool) (physical : Evolves (fun _ => false) X)
    (t j : Nat) (small : j≤t) :
    (frames (fun i => X i 0) t).1.testBit j=X (t-j) j := by
  let b := fun i => X i 0
  induction t using Nat.strongRecOn generalizing j with
  | ind t ih =>
    cases t with
    | zero =>
      obtain rfl : j=0 := by omega
      change (X 0 0).toNat.testBit 0=X 0 0
      cases X 0 0 <;> rfl
    | succ t =>
      induction j with
      | zero => exact advance_low (t+1) (b (t+1)) (frames b t).1 (frames b t).2
      | succ j hj =>
        have room : j≤t := by omega
        have same := hj (by omega)
        have prev := ih t (by omega) j room
        change (advance (t+1) (b (t+1)) (frames b t).1 (frames b t).2).testBit (j+1)=_
        rw [advance_succ _ _ _ _ _ small,show (advance (t+1) (b (t+1)) (frames b t).1 (frames b t).2).testBit j=X (t+1-j) j by exact same,prev]
        cases j with
        | zero =>
          have e := physical.1 t
          change _=X t 1
          simpa [Nat.testBit_shiftLeft] using (solve_physical e).symm
        | succ j =>
          obtain ⟨u,hu⟩ : ∃ u, t=u+1 := ⟨t-1,by omega⟩
          have old := ih u (by omega) j (by omega)
          have previous : (frames b t).2.testBit j=X (u-j) j := by rw [hu]; exact old
          have shifted : ((frames b t).2 <<< 1).testBit (j+1)=X (u-j) j := by
            simpa [Nat.testBit_shiftLeft] using previous
          rw [shifted]
          have physicalStep := physical.2 (u-j) j
          have first : t+1-(j+1)=(u-j)+1 := by omega
          have second : t-(j+1)=u-j := by omega
          have last : t+1-(j+1+1)=u-j := by omega
          rw [first,second,last]
          exact (solve_physical physicalStep).symm

theorem initial_digit (X : Nat → Nat → Bool) (physical : Evolves (fun _ => false) X) (t : Nat) :
    (frames (fun i => X i 0) t).1.testBit t=X 0 t := by
  simpa using diagonal X physical t t (Nat.le_refl _)

#print axioms scan_difference
#print axioms scan_bit
#print axioms scan_low
#print axioms scan_succ
#print axioms diagonal
#print axioms initial_digit
end W51.WallDiagonalScan
