import Init

namespace MathFleet.W104.FoldedReciprocity

/-- Pascal's recurrence for ordinary integer binomial coefficients. -/
def binom : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | _+1,0 => 1
  | n+1,k+1 => binom n k + binom n (k+1)

private theorem zero_left (n : Nat) : binom n 0 = 1 := by cases n <;> rfl
private theorem beyond (n k : Nat) (h : n<k) : binom n k=0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [binom,ih k (by omega),ih (k+1) (by omega)]
private theorem diagonal (n : Nat) : binom n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binom,ih,beyond n (n+1) (by omega)]

theorem symmetry : ∀ a b : Nat, binom (a+b) a = binom (a+b) b
  | 0,b => by simp [zero_left,diagonal]
  | a+1,0 => by simp [zero_left,diagonal]
  | a+1,b+1 => by
    have h₁ := symmetry a (b+1)
    have h₂ := symmetry (a+1) b
    rw [show (a+1)+(b+1)=(a+b+1)+1 by omega]
    change binom (a+b+1) a + binom (a+b+1) (a+1) = binom (a+b+1) b + binom (a+b+1) (b+1)
    rw [show a+(b+1)=a+b+1 by omega] at h₁
    rw [show (a+1)+b=a+b+1 by omega] at h₂
    omega
termination_by a b => a+b

private theorem period16 (n : Nat) : ∀ i : Fin 16, binom (n+16) i.val %2=binom n i.val %2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro i
    obtain ⟨k,hk⟩ := i
    cases k with
    | zero => simp [zero_left]
    | succ k =>
      change binom ((n+16)+1) (k+1)%2 = binom (n+1) (k+1)%2
      change (binom (n+16) k + binom (n+16) (k+1))%2 = (binom n k + binom n (k+1))%2
      rw [Nat.add_mod (binom (n+16) k) (binom (n+16) (k+1)),
          Nat.add_mod (binom n k) (binom n (k+1)),
          ih ⟨k,by omega⟩,ih ⟨k+1,hk⟩]

private theorem residue (n : Nat) (i : Fin 16) :
    binom n i.val %2 = binom (n%16) i.val %2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<16
    · rw [Nat.mod_eq_of_lt h]
    · have hd := period16 (n-16) i
      have e : n-16+16=n := by omega
      rw [e] at hd
      exact hd.trans ((ih (n-16) (by omega)).trans (by rw [show (n-16)%16=n%16 by omega]))

private def mismatch (n i : Nat) : Prop :=
  binom (2*n-i) i %2 ≠ binom (n+i) (2*i)%2
private instance (n i : Nat) : Decidable (mismatch n i) := by unfold mismatch; infer_instance

private theorem smallTable : ∀ r : Fin 16, 3 ≤ r.val →
    ∃ i : Fin 6, i.val ≤ r.val ∧ mismatch r.val i.val := by
  set_option maxRecDepth 10000 in decide
private theorem modTable : ∀ r : Fin 16,
    ∃ i : Fin 6,
      binom ((2*(16+r.val)-i.val)%16) i.val %2 ≠
      binom ((16+r.val+i.val)%16) (2*i.val)%2 := by decide

/-- The actual Pascal coefficients at the two reflected positions of the
reversed Dickson polynomial have opposite parity for every n≥3. -/
theorem reflected_binomial_mismatch (n : Nat) (hn : 3≤n) :
    ∃ i : Nat, i≤5 ∧ i≤n ∧ binom (2*n-i) i %2 ≠ binom (n+i) (n-i)%2 := by
  suffices H : ∃ i : Nat, i≤5 ∧ i≤n ∧ mismatch n i by
    obtain ⟨i,hi,hin,hm⟩ := H
    have hs := symmetry (n-i) (2*i)
    rw [show n-i+2*i=n+i by omega] at hs
    exact ⟨i,hi,hin,by rw [hs]; exact hm⟩
  by_cases h : n<16
  · obtain ⟨i,hi,hm⟩ := smallTable ⟨n,h⟩ hn
    exact ⟨i.val,by have := i.isLt; omega,hi,hm⟩
  · let r : Fin 16 := ⟨n%16,Nat.mod_lt _ (by decide)⟩
    obtain ⟨i,hm⟩ := modTable r
    have hi := i.isLt
    refine ⟨i.val,by omega,by omega,?_⟩
    unfold mismatch
    rw [residue _ ⟨i.val,by omega⟩,residue _ ⟨2*i.val,by omega⟩]
    have e₁ : (2*n-i.val)%16 = (2*(16+r.val)-i.val)%16 := by
      change (2*n-i.val)%16 = (2*(16+n%16)-i.val)%16
      omega
    have e₂ : (n+i.val)%16 = (16+r.val+i.val)%16 := by
      change (n+i.val)%16 = (16+n%16+i.val)%16
      omega
    rw [e₁,e₂]
    exact hm

/-- Integer coefficient lift of the binary power-sum recurrence
P₀=0, P₁=1 and P_(m+2)=P_(m+1)+T P_m. -/
def fold : Nat → Nat → Nat
  | 0,_ => 0
  | 1,k => binom 0 k
  | n+2,0 => fold (n+1) 0
  | n+2,k+1 => fold (n+1) (k+1) + fold n k

private theorem constantTerm (m : Nat) : fold (m+1) 0=1 := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

private theorem aboveDegree (m i : Nat) (h : m≤2*i) : fold m i = 0 := by
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      cases m with
      | zero =>
        cases i with
        | zero => omega
        | succ i => rfl
      | succ m =>
        cases i with
        | zero => omega
        | succ i =>
          change fold (m+1) (i+1)+fold m i=0
          rw [ih (m+1) (by omega) (i+1) (by omega),ih m (by omega) i (by omega)]

theorem folded_coefficient (k i : Nat) : fold (k+i+1) i = binom k i := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => exact aboveDegree _ _ (by omega)
  | succ k ih =>
    cases i with
    | zero => exact constantTerm (k+1)
    | succ i =>
      rw [show (k+1)+(i+1)+1=(k+i+1)+2 by omega]
      change fold (k+i+1+1) (i+1)+fold (k+i+1) i = binom k i + binom k (i+1)
      have hh := ih (i+1)
      rw [show k+(i+1)+1=k+i+1+1 by omega] at hh
      rw [hh,ih i,Nat.add_comm]

/-- The polynomial P_(2n+1) is not reciprocal once n≥3. -/
theorem not_reciprocal (n : Nat) (hn : 3≤n) :
    ∃ i : Nat, i≤5 ∧ i≤n ∧ fold (2*n+1) i%2 ≠ fold (2*n+1) (n-i)%2 := by
  obtain ⟨i,hi,hin,h⟩ := reflected_binomial_mismatch n hn
  have hl := folded_coefficient (2*n-i) i
  have hr := folded_coefficient (n+i) (n-i)
  rw [show 2*n-i+i+1=2*n+1 by omega] at hl
  rw [show n+i+(n-i)+1=2*n+1 by omega] at hr
  exact ⟨i,hi,hin,by rw [hl,hr]; exact h⟩

end MathFleet.W104.FoldedReciprocity
#print axioms MathFleet.W104.FoldedReciprocity.reflected_binomial_mismatch
#print axioms MathFleet.W104.FoldedReciprocity.folded_coefficient
#print axioms MathFleet.W104.FoldedReciprocity.not_reciprocal
