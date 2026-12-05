import Rule30FixedWestAnchors

/-!
# Reading a putative periodic center at factorially spaced dyadic exponents

For every period p, powers of two enter a cycle modulo p by exponent p.
Every cycle length in that argument is at most p, so n! aligns its phase for
all n ≥ p. This gives one sequence of scales independent of the candidate
center period and transient.
-/

namespace W51.FactorialScales

open W51.WestEdgeReadout

private theorem power_collision (p : ℕ) (hp : 0 < p) :
    ∃ i j : ℕ, i < j ∧ j ≤ p ∧ 2^i ≡ 2^j [MOD p] := by
  classical
  let f : Fin (p+1) → Fin p := fun i => ⟨2^i.val % p, Nat.mod_lt _ hp⟩
  by_contra none
  have inj : Function.Injective f := by
    intro a b hab
    have rem : 2^a.val ≡ 2^b.val [MOD p] := congrArg Fin.val hab
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact False.elim (none ⟨a.val,b.val,h,by omega,rem⟩)
    · exact h
    · exact False.elim (none ⟨b.val,a.val,h,by omega,rem.symm⟩)
  have impossible : p+1 ≤ p := by simpa using Fintype.card_le_of_injective f inj
  omega

/-- The factorial exponents have a common residue after exponent index p, even
when p has a nontrivial power of two as a divisor. -/
theorem powers_on_factorial_scales (p : ℕ) (positive : 0 < p) {k n : ℕ}
    (pk : p ≤ k) (kn : k ≤ n) : 2^n.factorial ≡ 2^k.factorial [MOD p] := by
  obtain ⟨i,j,ij,jp,collision⟩ := power_collision p positive
  let d := j-i
  have hd : 0 < d := by dsimp [d]; omega
  have dp : d ≤ p := by dsimp [d]; omega
  have step (u : ℕ) (hu : i ≤ u) : 2^(u+d) ≡ 2^u [MOD p] := by
    have h := collision.symm.mul_right (2^(u-i))
    rwa [← pow_add, ← pow_add,
      show j+(u-i)=u+d by dsimp [d]; omega, show i+(u-i)=u by omega] at h
  have many (t : ℕ) (ht : i ≤ t) (m : ℕ) : 2^(t+m*d) ≡ 2^t [MOD p] := by
    induction m with
    | zero => simpa only [Nat.zero_mul, Nat.add_zero] using (Nat.ModEq.refl (n := p) (2^t))
    | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (step _ (by omega)).trans ih
  have frac : d ∣ n.factorial - k.factorial :=
    Nat.dvd_sub (Nat.dvd_factorial hd (by omega)) (Nat.dvd_factorial hd (by omega))
  obtain ⟨z,hz⟩ := frac
  have kfac := Nat.self_le_factorial k
  have nd := Nat.factorial_le kn
  have align : n.factorial = k.factorial + z*d := by
    rw [Nat.mul_comm] at hz
    omega
  rw [align]
  exact many _ (by omega) _

private theorem clock_on_residue {α : Type*} {c : ℕ → α} {p T a b : ℕ}
    (clock : ∀ t, T ≤ t → c (t+p)=c t) (Ta : T ≤ a) (ab : a ≤ b)
    (congruent : a ≡ b [MOD p]) : c b = c a := by
  have blocks (q : ℕ) : c (a+q*p) = c a := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, clock _ (by omega), ih]
  obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' ab).mp congruent
  have gap : b=a+m*p := by rw [Nat.mul_comm] at hm; omega
  rw [gap]
  exact blocks m

private theorem time_large (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

/-- Under a tail clock, the parity measurement at any fixed predecessor is
constant on factorial dyadic exponents. The bound also covers a nonzero onset. -/
theorem stable_predecessor (p T b k n : ℕ) (positive : 0 < p) (hb : 0 < b)
    (clock : ∀ t, T ≤ t → Rule30.centerColumn (t+p)=Rule30.centerColumn t)
    (pk : p ≤ k) (late : T+b ≤ k) (kn : k ≤ n) :
    predecessor b n.factorial = predecessor b k.factorial := by
  have kfac := Nat.self_le_factorial k
  have nk := Nat.factorial_le kn
  have mk := time_large k.factorial
  have power : (2:ℕ)^k.factorial ≤ 2^n.factorial :=
    Nat.pow_le_pow_right (by decide) nk
  have modp := (powers_on_factorial_scales p positive pk kn).symm.mul_left 2
  have times : 2*2^k.factorial-b ≡ 2*2^n.factorial-b [MOD p] :=
    modp.sub_right (by omega) (by omega)
  rw [predecessor_read b n.factorial (Nat.factorial_pos _) hb (by omega),
    predecessor_read b k.factorial (Nat.factorial_pos _) hb (by omega)]
  exact clock_on_residue clock (by omega) (by omega) times

/-- Perpetual changes at a single fixed pair of western observation anchors on
these scales suffice to settle the center-column problem. -/
theorem root_of_factorial_changes
    (changes : ∃ b : ℕ, 0 < b ∧ ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧
      predecessor b n.factorial ≠ predecessor b k.factorial) :
    (type_of% @Rule30.centerColumn_not_eventually_periodic) := by
  obtain ⟨b,hb,never⟩ := changes
  rintro ⟨p,hp,T,clock⟩
  let k := max p (T+b)
  obtain ⟨n,hn,disagree⟩ := never k
  exact disagree (stable_predecessor p T b k n hp hb clock
    (Nat.le_max_left _ _) (Nat.le_max_right _ _) hn)

end W51.FactorialScales
