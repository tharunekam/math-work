import W51ForcedRanks

/-! For a fixed black-containing periodic input of period p, at least
one in each block of p observations is prescribed by R2's law. The
finite western rows avoiding a witness through width K therefore have
at most 2^(K-K/p) codes. Their proportion among the 2^K initial rows
is at most 2^(-floor(K/p)), uniformly in the phase and the word. -/
namespace W51.ForcedDensity
open W51.ForcedRanks W51.ForcedPrefixes

private theorem increment (w : Nat → Bool) (a n : Nat) :
    whites w (a+n)≤whites w a+n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change whites w ((a+n)+1)≤(whites w a+n)+1
    cases b : w (a+n) <;> simp only [whites,b,Bool.false_eq_true,if_false,if_true] <;> omega

private theorem bounded_block (w : Nat → Bool) (a p b : Nat) (small : b<p)
    (black : w (a+b)=true) : whites w (a+p)+1≤whites w a+p := by
  have before := increment w a b
  have after := increment w (a+b+1) (p-(b+1))
  rw [show a+b+1+(p-(b+1))=a+p by omega] at after
  have stable : whites w (a+b+1)=whites w (a+b) := by simp only [whites,black,if_true]
  rw [stable] at after
  omega

private theorem repeats {w : Nat → Bool} {p : Nat} (period : ∀ t, w (t+p)=w t) (a k : Nat) :
    w (a+k*p)=w a := by
  induction k with
  | zero => simp only [Nat.zero_mul,Nat.add_zero]
  | succ k ih => rw [Nat.succ_mul,←Nat.add_assoc,period,ih]

private theorem split_white (w : Nat → Bool) (a n : Nat) :
    whites w (a+n)=whites w a+whites (fun j => w (a+j)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if w (a+n) then whites w (a+n) else whites w (a+n)+1)=
      whites w a+(if w (a+n) then whites (fun j => w (a+j)) n else whites (fun j => w (a+j)) n+1)
    rw [ih]
    cases w (a+n) <;> rfl

theorem exact_periodic_count (w : Nat → Bool) (p : Nat) (period : ∀ t, w (t+p)=w t)
    (K : Nat) : whites w K=(K/p)*(whites w p)+whites w (K%p) := by
  have shifted (k : Nat) : (fun t => w (k*p+t))=w := by
    funext t
    rw [Nat.add_comm,repeats period]
  have whole (k : Nat) : whites w (k*p)=k*(whites w p) := by
    induction k with
    | zero => simp only [Nat.zero_mul,whites]
    | succ k ih =>
      rw [Nat.succ_mul,Nat.succ_mul,split_white,shifted,ih]
  have length : (K/p)*p+K%p=K := by
    have d := Nat.mod_add_div' K p
    omega
  have eq := split_white w ((K/p)*p) (K%p)
  rw [length,shifted,whole] at eq
  exact eq

theorem exact_periodic_codes (w : Nat → Bool) (p : Nat) (period : ∀ t, w (t+p)=w t)
    (K : Nat) : (2:Nat)^(whites w K)=(2^(whites w p))^(K/p)*2^(whites w (K%p)) := by
  rw [exact_periodic_count w p period,Nat.pow_add,Nat.mul_comm (K/p) (whites w p),Nat.pow_mul]

theorem white_count_bound (w : Nat → Bool) (p : Nat) (pos : 0<p)
    (period : ∀ t, w (t+p)=w t) (nonwhite : ∃ t, w t=true) (K : Nat) :
    whites w K+K/p≤K := by
  obtain ⟨t,h⟩ := nonwhite
  let b := t%p
  have small : b<p := Nat.mod_lt _ pos
  have phase : w b=true := by
    have eq := repeats period b (t/p)
    have sum : b+(t/p)*p=t := by
      dsimp only [b]
      exact Nat.mod_add_div' t p
    rw [sum] at eq
    exact eq.symm.trans h
  have whole (k : Nat) : whites w (k*p)+k≤k*p := by
    induction k with
    | zero => simp only [Nat.zero_mul,Nat.add_zero,whites,Nat.le_refl]
    | succ k ih =>
      have on : w (k*p+b)=true := by rw [Nat.add_comm,repeats period,phase]
      have gain := bounded_block w (k*p) p b small on
      rw [Nat.succ_mul]
      omega
  have main := whole (K/p)
  have tail := increment w ((K/p)*p) (K%p)
  have length : (K/p)*p+K%p=K := by
    have d := Nat.mod_add_div' K p
    omega
  rw [length] at tail
  omega

/-- At least floor(K/p) bits of the K-bit initial row have been fixed
in the exact finite bijection; the bound applies to both R2 classes. -/
theorem fraction_bound (w : Nat → Bool) (p : Nat) (pos : 0<p)
    (period : ∀ t, w (t+p)=w t) (nonwhite : ∃ t, w t=true) (K : Nat) :
    2^(K/p)*2^(whites w K)≤(2:Nat)^K := by
  rw [←Nat.pow_add]
  exact Nat.pow_le_pow_of_le (by decide) (by have h := white_count_bound w p pos period nonwhite K; omega)

theorem arbitrary_loss (w : Nat → Bool) (p : Nat) (pos : 0<p)
    (period : ∀ t, w (t+p)=w t) (nonwhite : ∃ t, w t=true) (m K : Nat) (large : m*p≤K) :
    2^m*2^(whites w K)≤(2:Nat)^K := by
  have h : m≤K/p := (Nat.le_div_iff_mul_le pos).mpr large
  rw [←Nat.pow_add]
  have bound := white_count_bound w p pos period nonwhite K
  exact Nat.pow_le_pow_of_le (by decide) (by omega)

/-- Any two legal rows with the same short code are the same western
initial condition. The map works for K=0 and for every cyclic phase. -/
theorem injective_survivors (w : Nat → Bool) (p : Nat) (pos : 0<p)
    (period : ∀ t, w (t+p)=w t) (nonwhite : ∃ t, w t=true) (K : Nat) :
    ∃ pack : (Fin K → Bool) → Fin (2^(K-K/p)),
      ∀ a b, (∀ i : Fin K, w i.val=true → encode w K a i≠w (i.val+1)) →
        (∀ i : Fin K, w i.val=true → encode w K b i≠w (i.val+1)) → pack a=pack b → a=b := by
  have bound := white_count_bound w p pos period nonwhite K
  have fits : (2:Nat)^(whites w K)≤2^(K-K/p) := Nat.pow_le_pow_of_le (by decide) (by omega)
  let pack (a : Fin K → Bool) : Fin (2^(K-K/p)) :=
    ⟨(code w K a).val,Nat.lt_of_lt_of_le (code w K a).isLt fits⟩
  refine ⟨pack,?_⟩
  intro a b ha hb eq
  have identical : code w K a=code w K b := Fin.ext (congrArg Fin.val eq)
  exact (row_code w K a ha).symm.trans ((congrArg (row w K) identical).trans (row_code w K b hb))

#print axioms exact_periodic_count
#print axioms exact_periodic_codes
#print axioms white_count_bound
#print axioms fraction_bound
#print axioms arbitrary_loss
#print axioms injective_survivors
end W51.ForcedDensity
