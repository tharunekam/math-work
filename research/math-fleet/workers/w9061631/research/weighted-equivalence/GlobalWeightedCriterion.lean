import RegisteredComposite

/-! For every finite height, verifying the usual three-unit-fraction conjecture
is logically equivalent to verifying the registered weighted divisor condition
at all denominators relatively prime to 5. -/
namespace SierpinskiEgyptianWeighted
open SierpinskiEgyptianFractionConjecture

theorem decomposition_of_weighted {n : ℕ} (hn : 0<n) (w : Weighted n) :
    HasSierpinskiDecomposition n := by
  obtain ⟨x,low,_,a,b,da,db,which⟩ := w
  have hx : 0<x := by omega
  have prod : 0<n*x := Nat.mul_pos hn hx
  have da' : a∣n*x := da.trans (dvd_mul_left x n)
  have split : ∃ u v : ℕ, 0<u ∧ 0<v ∧ u*v=(n*x)^2 ∧
      (5*x-n)∣n*x+u ∧ (5*x-n)∣n*x+v := by
    rcases which with first|second
    · exact NestedFiveTrial.factor_pair_of_divisors prod da' (db.trans (dvd_mul_left x n)) first
    · exact NestedFiveTrial.factor_pair_of_divisors prod da' (Nat.mul_dvd_mul_left n db) second
  obtain ⟨u,v,_,_,row,du,dv⟩ := split
  exact FiveTrial.from_factor_pair hn x (5*x-n) u v hx (by omega) (by omega) row du dv

theorem five_is_exception : HasSierpinskiDecomposition 5 ∧ ¬Weighted 5 := by
  constructor
  · exact ⟨2,3,6,by decide,by decide,by decide,by norm_num⟩
  · rintro ⟨x,low,upper,a,b,da,db,first|second⟩
    · have hx : 0<x := by omega
      have ha := Nat.pos_of_dvd_of_pos da hx
      have hb := Nat.pos_of_dvd_of_pos db hx
      have ax := Nat.le_of_dvd hx da
      have bx := Nat.le_of_dvd hx db
      have fb := Nat.le_of_dvd (by omega : 0<a+b) first
      omega
    · have hx : 0<x := by omega
      have ha := Nat.pos_of_dvd_of_pos da hx
      have ax := Nat.le_of_dvd hx da
      have modFive : 5∣5*x-5 := Nat.dvd_sub (dvd_mul_right 5 x) (dvd_refl 5)
      have cut : 5∣a := (Nat.dvd_add_iff_left (dvd_mul_right 5 b)).mpr (modFive.trans second)
      have := Nat.le_of_dvd ha cut
      omega

theorem bounded_iff {B : ℕ} :
    (∀ n : ℕ, 2≤n → n≤B → HasSierpinskiDecomposition n) ↔
      (∀ n : ℕ, 2≤n → n≤B → (¬5∣n) → Weighted n) := by
  constructor
  · intro known n lower upper free
    obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (show n≠1 by omega)
    have bound : p≤B := (Nat.le_of_dvd (by omega) div).trans upper
    have notFive : p≠5 := by intro eqn; exact free (eqn ▸ div)
    have base := weighted_of_decomposition hp notFive (known p hp.two_le bound)
    obtain ⟨c,form⟩ := div
    have positive : 0<c := by
      by_contra! z
      have zero : c=0 := by omega
      simp [zero] at form
      omega
    simpa only [form,Nat.mul_comm c p] using scale positive base
  · intro known n lower upper
    by_cases mult : 5∣n
    · exact FiveTrial.of_divisor (by omega) mult five_is_exception.1
    · exact decomposition_of_weighted (by omega) (known n lower upper mult)

/-- A finite result through B settles every composite through B² for the
weighted criterion away from 5, because its smallest prime factor is at most B. -/
theorem composite_through_square {B n : ℕ}
    (known : ∀ m : ℕ, 2 ≤ m → m≤B → HasSierpinskiDecomposition m)
    (low : 2≤n) (high : n≤B^2) (composite : ¬n.Prime) (free : ¬5∣n) : Weighted n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have div : p∣n := Nat.minFac_dvd n
  have sq : p^2≤n := Nat.minFac_sq_le_self (by omega) composite
  have bound : p≤B := by
    by_contra! larger
    have strict : B*B<p*p := calc
      B*B ≤ B*p := Nat.mul_le_mul_left B (Nat.le_of_lt larger)
      _ < p*p := Nat.mul_lt_mul_of_pos_right larger hp.pos
    have product : p*p≤B*B := by simpa only [pow_two] using sq.trans high
    omega
  have p5 : p≠5 := by intro eqn; exact free (eqn ▸ div)
  have wp := weighted_of_decomposition hp p5 (known p hp.two_le bound)
  obtain ⟨c,form⟩ := div
  have positive : 0<c := by
    by_contra! z
    have zero : c=0 := by omega
    simp [zero] at form
    omega
  simpa only [form,Nat.mul_comm c p] using scale positive wp

/-- Any independently validated full finite Egyptian computation at height
10^17 implies the exact numerical conclusion of the registered H1. -/
theorem weighted_in_registered_window
    (known : ∀ n : ℕ, 2≤n → n≤10^17 → HasSierpinskiDecomposition n)
    {p : ℕ} (low : 10^15<p) (high : p≤10^17) (base : p%278460=1) : Weighted p := by
  apply (bounded_iff.mp known) p (by omega) high
  have n1 : p%5=1 := calc
    p%5=(p%278460)%5 := (Nat.mod_mod_of_dvd p (by decide : 5∣278460)).symm
    _=1 := by rw [base]
  intro d
  have := Nat.mod_eq_zero_of_dvd d
  omega

end SierpinskiEgyptianWeighted
