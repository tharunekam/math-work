import Init

/-!
Conditional lower bounds for the two remaining next-prime-11 branches of Erdős 1052.
The arithmetic bounds are from the W99 supplier audit at 2c16b938. That audit credits
the W43 search, @nocluetoday (52334), @PianothShaveck (40581) and @alanaut24.
Each theorem checks every smaller multiplier, including odd multipliers. It uses a
support floor, primality through its factorization consequence, and named forbidden
divisors of the successor. Connecting those hypotheses to a full support is separate.
-/

namespace MathFleet.W99.PrefixSupplierBounds

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FactorFree (r : Nat) : Prop :=
  ∀ x y : Nat, 2 ≤ x → 2 ≤ y → r ≠ x * y

namespace Application

/-- A finite multiplication-table test for the small prime divisors used below. -/
structure PrimeFacts (p : Nat) : Prop where
  large : 2 ≤ p
  one : ¬ p ∣ 1
  two : ¬ p ∣ 2
  split : ∀ a b : Fin p, a.val * b.val % p = 0 → a.val = 0 ∨ b.val = 0

private theorem split_dvd {p x y : Nat} (h : PrimeFacts p) (hd : p ∣ x*y) :
    p ∣ x ∨ p ∣ y := by
  have pos : 0 < p := by have := h.large; omega
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.mul_mod] at hz
  rcases h.split ⟨x%p, Nat.mod_lt _ pos⟩ ⟨y%p, Nat.mod_lt _ pos⟩ hz with hx | hy
  · exact Or.inl (Nat.dvd_of_mod_eq_zero hx)
  · exact Or.inr (Nat.dvd_of_mod_eq_zero hy)

private theorem not_in_member {p q : Nat} (hp : 2 ≤ p) (lt : p < q) (hq : FactorFree q) :
    ¬ p ∣ q := by
  rintro ⟨k, hk⟩
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    cases k with
    | zero => simp at hk; omega
    | succ k => exact hq p _ hp (by omega) hk

private theorem not_in_product {p : Nat} (h : PrimeFacts p) (s : List Nat)
    (members : ∀ q ∈ s, ¬ p ∣ q) : ¬ p ∣ s.prod := by
  induction s with
  | nil => exact h.one
  | cons x xs ih =>
    intro hd
    rcases split_dvd h hd with hx | hs
    · exact members x (.head _) hx
    · exact ih (fun q hq => members q (.tail x hq)) hs

private theorem not_in_two_pow {p : Nat} (h : PrimeFacts p) (a : Nat) : ¬ p ∣ 2^a := by
  induction a with
  | zero => exact h.one
  | succ n ih =>
    intro hd
    rw [Nat.pow_succ] at hd
    exact (split_dvd h hd).elim ih h.two

private theorem successor_dvd {r : Nat} {s : List Nat} (hr : r ∈ s) :
    r+1 ∣ (s.map (fun q => q+1)).prod := by
  induction s with
  | nil => nomatch hr
  | cons q qs ih =>
    rcases List.mem_cons.mp hr with e | hm
    · subst q; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih hm) (q+1)

def Identity (L a K : Nat) (s : List Nat) : Prop :=
  L * (s.map (fun q => q+1)).prod = 2^a*K*s.prod

private theorem divides_rhs {p r L a K : Nat} {s : List Nat} (E : Identity L a K s)
    (hr : r ∈ s) (hd : p ∣ r+1) : p ∣ 2^a*K*s.prod := by
  have h := Nat.dvd_mul_left_of_dvd (Nat.dvd_trans hd (successor_dvd hr)) L
  rwa [E] at h

private theorem excludes_rhs {p floor a K : Nat} {s : List Nat} (h : PrimeFacts p)
    (lt : p < floor) (coef : ¬ p ∣ K)
    (members : ∀ q ∈ s, FactorFree q ∧ floor ≤ q) : ¬ p ∣ 2^a*K*s.prod := by
  have no_member : ∀ q ∈ s, ¬ p ∣ q := by
    intro q hq
    exact not_in_member h.large (Nat.lt_of_lt_of_le lt (members q hq).2) (members q hq).1
  intro hd
  rcases split_dvd h hd with hp | hs
  · exact (split_dvd h hp).elim (not_in_two_pow h a) coef
  · exact not_in_product h s no_member hs

private theorem excludes {p r floor L a K : Nat} {s : List Nat} (h : PrimeFacts p)
    (lt : p < floor) (coef : ¬ p ∣ K) (members : ∀ q ∈ s, FactorFree q ∧ floor ≤ q)
    (E : Identity L a K s) (hr : r ∈ s) : ¬ p ∣ r+1 :=
  fun hd => excludes_rhs h lt coef members (divides_rhs E hr hd)

private theorem excludes_square {p r floor L a K : Nat} {s : List Nat} (h : PrimeFacts p)
    (lt : p < floor) (coef : ¬ p ∣ K) (members : ∀ q ∈ s, FactorFree q ∧ floor ≤ q)
    (E : Identity L a (p*K) s) (hr : r ∈ s) : ¬ p*p ∣ r+1 := by
  intro hd
  have hrhs := divides_rhs E hr hd
  have regroup : 2^a*(p*K)*s.prod = p*(2^a*K*s.prod) := by ac_rfl
  rw [regroup] at hrhs
  have pos : 0 < p := by have := h.large; omega
  exact excludes_rhs h lt coef members (Nat.dvd_of_mul_dvd_mul_left pos hrhs)


#print axioms excludes
#print axioms excludes_square

end Application
end MathFleet.W99.PrefixSupplierBounds
