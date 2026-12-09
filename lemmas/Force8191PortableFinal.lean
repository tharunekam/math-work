module
prelude
public import Force8191ListBalance
public import Force8191TerminalPowers
public import Force8191ForestBound
public import Force8191Reduced

@[expose] public section
namespace Force8191PortableFinal

open Force8191Euler Force8191ListBalance Force8191TerminalPowers

private theorem odd_of_prime {p : Nat} (prime : PrimeByDivisors p) (neq : p ≠ 2) : p % 2 = 1 := by
  by_cases h : p % 2 = 0
  · rcases prime.2 2 (Nat.dvd_of_mod_eq_zero h) with h₁ | h₂ <;> omega
  · omega

private theorem seed5 {a : Nat} (ha : a%4=2) : 5 ∣ 2^a+1 := by
  have periodic (k : Nat) : (2^(4*k+2))%5 = 4 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 4*(k+1)+2 = (4*k+2)+4 by omega, Nat.pow_add, Nat.mul_mod, ih]
  have h := periodic (a/4)
  rw [show 4*(a/4)+2 = a by omega] at h
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- Every fixed ordinary prime other than 5 and the three terminal primes
has a specific successor in the fixed core which already consumes it. -/
private theorem coreSupplier {q : Nat} (hq : q ∈ core) (h5 : q ≠ 5)
    (h1 : q ≠ 1303) (h2 : q ≠ 3301) (h3 : q ≠ 3361) :
    ∃ r ∈ core, q ∣ r+1 := by
  have cert : core.all (fun q => decide (q=5 ∨ q=1303 ∨ q=3301 ∨ q=3361) ||
      core.any (fun r => decide (q ∣ r+1))) = true := by decide +kernel
  have H := List.all_eq_true.mp cert q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at H
  rcases H with H | H
  · omega
  · exact H

/-- The raw hypotheses are ordinary-prime membership, their exact product balance,
the small-prime classification and the four supplier laws. The core split,
positive exponent, leaf classification, reciprocal bound and contradiction are proved here. -/
theorem forced {n a e : Nat} (P : List Nat) (nd : P.Nodup)
    (ordinary : ∀ p ∈ P, PrimeByDivisors p ∧ p ≠ 2 ∧ p ∣ n)
    (included : ∀ p ∈ core, p ∈ P)
    (balance : (2^a+1)*(1+41^e)*eulerNum P = 2^(a+1)*41^e*P.prod)
    (small : ∀ p ∈ P, p ≤ 5641 → p ∈ core)
    (child : ∀ q, PrimeByDivisors q → q ≠ 2 → q ≠ 41 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (unique : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r)
    (seedExclusive : ∀ q ∈ P, q ∣ 2^a+1 → ∀ p ∈ P, ¬q ∣ p+1)
    (squareFree : ∀ q ∈ P, ∀ p ∈ P, ¬q*q ∣ p+1)
    (ha : a%4 = 2) (ha64 : 64 ≤ a) (he : 1048576 ∣ e) : 8191 ∣ n := by
  apply Classical.byContradiction
  intro absent
  let V := outside P
  have inP {p : Nat} (hp : p ∈ V) := (mem_outside.mp hp).1
  have out {p : Nat} (hp : p ∈ V) := (mem_outside.mp hp).2
  have odd {p : Nat} (hp : p ∈ P) := odd_of_prime (ordinary p hp).1 (ordinary p hp).2.1
  have large (p : Nat) (hp : p ∈ V) : 5641 < p := by
    apply Nat.lt_of_not_ge
    exact fun hs => out hp (small p (inP hp) hs)
  have rep (p : Nat) (hp : p ∈ V) (leaf : ∀ q ∈ V, ¬q ∣ p+1) :
      ∃ b c C : Nat, 1≤b ∧ C ∈ Force8191ForestBound.caps ∧ p+1 = 2^b*41^c*C := by
    have sq (q : Nat) (hq : q ∈ core) := squareFree q (included q hq) p (inP hp)
    apply classify (p+1) (by omega) (Nat.dvd_of_mod_eq_zero (by have := odd (inP hp); omega))
      _ (sq _ (by decide)) (sq _ (by decide)) (sq _ (by decide))
    intro q prime hd
    by_cases h2 : q=2
    · exact Or.inl h2
    by_cases h41 : q=41
    · exact Or.inr (Or.inl h41)
    have hq := child q prime h2 h41 p (inP hp) hd
    by_cases hc : q ∈ core
    · by_cases term : q=1303 ∨ q=3301 ∨ q=3361
      · exact Or.inr (Or.inr term)
      have h5 : q ≠ 5 := by
        intro eq
        subst q
        exact seedExclusive 5 hq (seed5 ha) p (inP hp) hd
      obtain ⟨r, hr, divides⟩ := coreSupplier hc h5 (by omega) (by omega) (by omega)
      have eq := unique q hq p (inP hp) r (included r hr) hd divides
      exact (out hp (eq ▸ hr)).elim
    · exact (leaf q (mem_outside.mpr ⟨hq,hc⟩) hd).elim
  have cap := Force8191ForestBound.mass_bound V (nodup_outside nd) large
    (fun hm => absent (ordinary _ (inP hm)).2.2)
    (by
      intro p hp d h1 hlt zero
      rcases (ordinary p (inP hp)).1.2 d (Nat.dvd_of_mod_eq_zero zero) with h|h <;> omega)
    (fun q hq p hp r hr => unique q (inP hq) p (inP hp) r (inP hr))
    (fun _ hp _ hq => edge (odd (inP hp)) (odd (inP hq))) rep
  have hpos : 0 < P.prod := List.prod_pos_iff_forall_pos_nat.mpr (fun p hp =>
    Nat.lt_trans (by decide : 0 < 1) (ordinary p hp).1.1)
  have expBound := Nat.le_of_dvd (exponent_pos hpos balance) he
  have hu : 2^32 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  have hv : 41^4 ≤ 41^e := Nat.pow_le_pow_right (by decide) (by omega)
  apply Force8191Euler.impossible hu hv V
    (List.prod_pos_iff_forall_pos_nat.mpr (fun p hp => by have := large p hp; omega))
    (Force8191Reduced.residual V cap (fun p hp => by have := large p hp; omega))
  obtain ⟨den,num⟩ := split nd included
  rw [den,num,Nat.pow_succ] at balance
  simpa only [V, Nat.add_comm 1 (41^e), Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using balance

end Force8191PortableFinal
