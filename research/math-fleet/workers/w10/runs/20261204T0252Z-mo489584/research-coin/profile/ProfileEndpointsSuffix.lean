/- Append after ConditionalClassification. These two elementary endpoint
lemmas give the unbounded alphabet and the height H≥2 from the actual source. -/
namespace OMA.CoinProfileEndpoints489584

open OMA.S_mo_489584 OMA.CoinMaximum489584

private theorem sum_cap (T : Multiset ℕ) (a : ℕ) (h : ∀ s ∈ T, s ≤ a) :
    T.sum ≤ T.card*a := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons s U ih =>
    have hs := h s (Multiset.mem_cons_self _ _)
    have hu := ih (fun b hb => h b (Multiset.mem_cons.mpr (Or.inr hb)))
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.succ_mul]
    omega

theorem denominations_unbounded_of_bounded_payments {S : Set ℕ}
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (K : ℕ) (hK : ∀ n, (R n).card ≤ K) : ∀ a : ℕ, ∃ s > a, s ∈ S := by
  intro a
  by_contra! hno
  let n := K*a+1
  have hall (s : ℕ) (hs : s ∈ R n) : s ≤ a := by
    by_contra! hgt
    exact (hno s hgt) ((hR n).1.1 s hs)
  have hsum := (sum_cap (R n) a hall).trans (Nat.mul_le_mul_right a (hK n))
  rw [(hR n).1.2] at hsum
  dsimp [n] at hsum
  omega

private theorem low_payment_mem {T : Multiset ℕ} (hpos : 0 < T.sum) (hc : T.card ≤ 1) :
    T.sum ∈ T := by
  induction T using Multiset.induction_on with
  | empty => simp at hpos
  | cons a U ih =>
    have hcard : U.card = 0 := by rw [Multiset.card_cons] at hc; omega
    have hz := Multiset.card_eq_zero.mp hcard
    subst U
    simp

theorem height_at_least_two_of_unbounded_gaps {S : Set ℕ}
    (hgap : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D < c)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (p H A : ℕ) (hp : 0 < p) (hA : ∀ n ≥ A, (R (p*n)).card ≤ H) : 2 ≤ H := by
  by_contra! hsmall
  obtain ⟨a, _, hgap'⟩ := hgap (p*(A+1))
  let n := a/p+A+1
  have hmul : p*n = a/p*p+p*(A+1) := by dsimp [n]; ring
  have hdiv := Nat.div_add_mod a p
  rw [Nat.mul_comm p (a/p)] at hdiv
  have hmod := Nat.mod_lt a hp
  have ha0 := Nat.div_mul_le_self a p
  have hp' : p ≤ p*(A+1) := by
    have hh := Nat.mul_le_mul_left p (show 1 ≤ A+1 by omega)
    simpa using hh
  have hlt : a < p*n := by omega
  have hle : p*n ≤ a+p*(A+1) := by omega
  have hnA : A ≤ n := (Nat.le_add_left A (a/p)).trans (Nat.le_succ _)
  have hcard := hA n hnA
  have hpos : 0 < (R (p*n)).sum := by rw [(hR _).1.2]; omega
  have hmem := low_payment_mem hpos (by omega : (R (p*n)).card ≤ 1)
  have hcoin := (hR (p*n)).1.1 _ hmem
  rw [(hR _).1.2] at hcoin
  exact (Nat.not_lt_of_ge hle) (hgap' _ hcoin hlt)

end OMA.CoinProfileEndpoints489584

#print axioms OMA.CoinProfileEndpoints489584.denominations_unbounded_of_bounded_payments
#print axioms OMA.CoinProfileEndpoints489584.height_at_least_two_of_unbounded_gaps
