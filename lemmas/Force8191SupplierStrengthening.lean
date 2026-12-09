module
prelude
public import Force8191ForestMembership
public import Force8191ListBalance
public import Force8191TerminalPowers
import all Force8191PortableFinal
import all Force8191WheelForest

public section
namespace Force8191SupplierStrengthening
open Force8191Euler Force8191ListBalance Force8191TerminalPowers Force8191PortableFinal

private theorem product_odd (ps : List Nat) (h : ∀ p ∈ ps, p%2=1) : ps.prod%2=1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.prod_cons,Nat.mul_mod,h p (List.mem_cons_self ..),
      ih (fun q hq => h q (List.mem_cons_of_mem p hq))]

/-- Force 8191 from the raw ordinary-prime supplier laws with only four copies
of 41 required and no independent lower bound on the binary exponent. -/
theorem forced {n a e : Nat} (P : List Nat) (nd : P.Nodup)
    (ordinary : ∀ p ∈ P, PrimeByDivisors p ∧ p ≠ 2 ∧ p ∣ n)
    (included : ∀ p ∈ core, p ∈ P)
    (balance : (2^a+1)*(1+41^e)*eulerNum P = 2^(a+1)*41^e*P.prod)
    (small : ∀ p ∈ P, p ≤ 5641 → p ∈ core)
    (child : ∀ q, PrimeByDivisors q → q ≠ 2 → q ≠ 41 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (unique : ∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p+1 → q ∣ r+1 → p=r)
    (seedExclusive : ∀ q ∈ P, q ∣ 2^a+1 → ∀ p ∈ P, ¬q ∣ p+1)
    (squareFree : ∀ q ∈ P, ∀ p ∈ P, ¬q*q ∣ p+1)
    (ha : a%4 = 2) (he : 4 ≤ e) : 8191 ∣ n := by
  let V := outside P
  have inP {p : Nat} (hp : p ∈ V) := (mem_outside.mp hp).1
  have out {p : Nat} (hp : p ∈ V) := (mem_outside.mp hp).2
  have odd {p : Nat} (hp : p ∈ P) := odd_of_prime (ordinary p hp).1 (ordinary p hp).2.1
  have large (p : Nat) (hp : p ∈ V) : 5641 < p := by
    apply Nat.lt_of_not_ge
    exact fun hs => out hp (small p (inP hp) hs)
  have rep (p : Nat) (hp : p ∈ V) (leaf : ∀ q ∈ V, ¬q ∣ p+1) :
      ∃ b c C : Nat, 1≤b ∧ C ∈ Force8191WheelForest.caps ∧ p+1 = 2^b*41^c*C := by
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

  have hV := Force8191ForestMembership.forced (a := a) he V (nodup_outside nd) large
    (product_odd V (fun _ hp => odd (inP hp)))
    (by
      intro p hp d h1 hlt zero
      rcases (ordinary p (inP hp)).1.2 d (Nat.dvd_of_mod_eq_zero zero) with h|h <;> omega)
    (fun q hq p hp r hr => unique q (inP hq) p (inP hp) r (inP hr))
    (fun _ hp _ hq => edge (odd (inP hp)) (odd (inP hq))) rep

  have bal : (2^a+1)*(41^e+1)*eulerNum core*eulerNum V =
      2*2^a*41^e*core.prod*V.prod := by
    obtain ⟨den,num⟩ := split nd included
    rw [den,num,Nat.pow_succ] at balance
    simpa only [V, Nat.add_comm 1 (41^e), Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using balance
  exact (ordinary 8191 (inP (hV bal))).2.2

end Force8191SupplierStrengthening
