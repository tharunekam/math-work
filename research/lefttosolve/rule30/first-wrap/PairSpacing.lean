prelude
import Init.Omega

namespace Rule30PairSpacing

/-- A sum on the consecutive sites starting at s. -/
def window (f : Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f s+window f (s+1) k

def mark (f : Nat → Bool) (n : Nat) : Nat := if f n then 1 else 0

/-- Count ordered forward pairs at distances from one through L, anchored at t. -/
def collisions (f : Nat → Bool) (L t : Nat) : Nat :=
  if f t then window (mark f) (t+1) L else 0

theorem add_window (f : Nat→Nat) (s a b : Nat) :
    window f s (a+b)=window f s a+window f (s+a) b := by
  induction a generalizing s with
  | zero => simp [window]
  | succ a ih =>
    rw [Nat.succ_add,window,window,ih]
    rw [show s+(a+1)=(s+1)+a by omega]; omega

private theorem monotone (f : Nat→Nat) (s a b : Nat) (h : a≤b) : window f s a≤window f s b := by
  have e:b=a+(b-a):=by omega
  conv => rhs;rw [e,add_window]
  omega

/-- After the first marked site in a short block, every other mark is charged to a pair. -/
theorem local_bound (f : Nat→Bool) (L s k : Nat) (short : k≤L+1) :
    window (mark f) s k≤1+window (collisions f L) s k := by
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [window,window]
    cases bit:f s
    · rw [show mark f s=0 by simp [mark,bit],show collisions f L s=0 by simp [collisions,bit],Nat.zero_add,Nat.zero_add]
      exact ih (s+1) (by omega)
    · have tail:=monotone (mark f) (s+1) k L (by omega)
      rw [show mark f s=1 by simp [mark,bit],show collisions f L s=window (mark f) (s+1) L by simp [collisions,bit]]
      exact Nat.le_trans (Nat.add_le_add_left tail _) (by omega)

theorem block_bound (f : Nat→Bool) (L s q : Nat) :
    window (mark f) s (q*(L+1))≤q+window (collisions f L) s (q*(L+1)) := by
  induction q generalizing s with
  | zero=>simp [window]
  | succ q ih=>
    rw [Nat.succ_mul,add_window (mark f) s (q*(L+1)) (L+1),add_window (collisions f L) s (q*(L+1)) (L+1)]
    have old:=ih s
    have last:=local_bound f L (s+q*(L+1)) (L+1) (by omega)
    omega

/-- A finite upper bound on singleton frequency using pair counts at fixed short lags. -/
theorem prefix_bound (f : Nat→Bool) (L N : Nat) :
    window (mark f) 0 N≤N/(L+1)+1+window (collisions f L) 0 N := by
  let q:=N/(L+1)
  let b:=N%(L+1)
  have rem:b<L+1:=Nat.mod_lt _ (by omega)
  have split:N=q*(L+1)+b:=by
    have h:=Nat.mod_add_div N (L+1)
    dsimp only [q,b]
    rw [Nat.mul_comm (N/(L+1)) (L+1),Nat.add_comm]
    exact h.symm
  have full:=block_bound f L 0 q
  have extra:=local_bound f L (0+q*(L+1)) b (by omega)
  conv => lhs;rw [split,add_window]
  conv => rhs;arg 2;rw [split,add_window]
  change _≤q+1+_
  omega

end Rule30PairSpacing
#print axioms Rule30PairSpacing.local_bound
#print axioms Rule30PairSpacing.block_bound
#print axioms Rule30PairSpacing.prefix_bound
