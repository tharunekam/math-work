import Init

/-! Inert prime divisors of three residuals at the same prescribed input. -/

namespace SunRayInert

def PrimeByDivisors (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def InertFactor (p r : Nat) : Prop :=
  PrimeByDivisors p ∧ p % 4 = 3 ∧ p ∣ r

/-- No inert prime divides both numbers. -/
def Separated (r s : Nat) : Prop :=
  ∀ p, InertFactor p r → ¬ p ∣ s

private theorem unit_of_prime {p n : Nat} (prime : PrimeByDivisors p) (h : ¬p ∣ n) :
    p.Coprime n := by
  rcases prime.2 (p.gcd n) (Nat.gcd_dvd_left p n) with one | eqn
  · exact one
  · exact False.elim (h (eqn ▸ Nat.gcd_dvd_right p n))

private theorem prime_dvd_mul {p a b : Nat} (prime : PrimeByDivisors p)
    (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((unit_of_prime prime ha).dvd_of_dvd_mul_left h)

private theorem inert_unit20 {p : Nat} (prime : PrimeByDivisors p) (hp : p%4=3) :
    p.Coprime 20 := by
  apply unit_of_prime prime
  intro h
  have small := Nat.le_of_dvd (by decide : 0 < 20) h
  have table : ∀ x : Fin 21, x.val%4=3 → ¬x.val∣20 := by decide +kernel
  exact table ⟨p, by omega⟩ hp h

private theorem inert60 {p j d : Nat} (prime : PrimeByDivisors p) (hp : p%4=3)
    (h : p ∣ 60*(4^j*25^d)) : p=3 := by
  have twenty := inert_unit20 prime hp
  have four := Nat.Coprime.coprime_dvd_right (by decide : 4∣20) twenty
  have five := Nat.Coprime.coprime_dvd_right (by decide : 5∣20) twenty
  have twentyFive : p.Coprime 25 := five.pow_right 2
  have unit := twenty.mul_right ((four.pow_right j).mul_right (twentyFive.pow_right d))
  have h' : p ∣ (20*(4^j*25^d))*3 := by
    rw [show (20*(4^j*25^d))*3 = 60*(4^j*25^d) by grind]
    exact h
  have three := unit.dvd_of_dvd_mul_left h'
  have small := Nat.le_of_dvd (by decide : 0 < 3) three
  omega

/-- The only inert prime which can divide two of the three residuals is 3.
The common first square is absorbed into N; the second roots are
2^j*5^d, 2^(j+1)*5^d and 2^(j+2)*5^d. -/
theorem common_inert {N r s t j d p : Nat} (prime : PrimeByDivisors p) (hp : p%4=3)
    (h₀ : N = 4^j*25^d + r) (h₁ : N = 4*(4^j*25^d) + s)
    (h₂ : N = 16*(4^j*25^d) + t) :
    (p∣r → p∣s → p=3) ∧ (p∣r → p∣t → p=3) ∧ (p∣s → p∣t → p=3) := by
  let T := 4^j*25^d
  change N=T+r at h₀
  change N=4*T+s at h₁
  change N=16*T+t at h₂
  have shared (a b k : Nat) (diff : a-b=k*T) (scale : k∣60) (ha : p∣a) (hb : p∣b) : p=3 := by
    have dvd := Nat.dvd_sub ha hb
    rw [diff] at dvd
    exact inert60 prime hp (Nat.dvd_trans dvd (Nat.mul_dvd_mul_right scale T))
  exact ⟨shared r s 3 (by omega) (by decide), shared r t 15 (by omega) (by decide),
    shared s t 12 (by omega) (by decide)⟩

/-- One test at 3 suffices for pairwise separation of the inert divisors. -/
theorem three_separated {N r s t j d : Nat} (h₀ : N = 4^j*25^d+r)
    (h₁ : N = 4*(4^j*25^d)+s) (h₂ : N = 16*(4^j*25^d)+t) (no3 : ¬3∣r) :
    Separated r s ∧ Separated r t ∧ Separated s t := by
  have no3s : ¬3∣s := by
    intro hs
    apply no3
    rw [show r=s+3*(4^j*25^d) by omega]
    exact Nat.dvd_add hs (Nat.dvd_mul_right ..)
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨prime, hp, hr⟩ hs
    exact no3 ((common_inert prime hp h₀ h₁ h₂).1 hr hs ▸ hr)
  · rintro p ⟨prime, hp, hr⟩ ht
    exact no3 ((common_inert prime hp h₀ h₁ h₂).2.1 hr ht ▸ hr)
  · rintro p ⟨prime, hp, hs⟩ ht
    exact no3s ((common_inert prime hp h₀ h₁ h₂).2.2 hs ht ▸ hs)

/-- Each inert-prime exponent is even, expressed by exclusion of an exact odd power.
This definition uses only ordinary natural divisibility. -/
def Clear (r : Nat) : Prop :=
  ∀ p, PrimeByDivisors p → p%4=3 →
    ∀ k u, r=p^(2*k+1)*u → p∣u

private theorem clear_left {r s : Nat} (sep : Separated r s) (ok : Clear (r*s)) : Clear r := by
  intro p prime hp k u eqn
  have hpr : p∣r := by
    rw [eqn, Nat.pow_succ]
    exact Nat.dvd_trans (Nat.dvd_mul_left p _) (Nat.dvd_mul_right ..)
  have hps := sep p ⟨prime,hp,hpr⟩
  have step := ok p prime hp k (u*s) (by rw [eqn, Nat.mul_assoc])
  exact (prime_dvd_mul prime step).resolve_right hps

private theorem separated_symm {r s : Nat} (h : Separated r s) : Separated s r := by
  rintro p ⟨prime,hp,hs⟩ hr
  exact h p ⟨prime,hp,hr⟩ hs

/-- A single positive two-square divisor test on the product certifies all three
residuals simultaneously. In an application the two-square theorem turns each
conclusion into a pair of unrestricted square roots. -/
theorem clear_of_product {N r s t j d : Nat} (h₀ : N = 4^j*25^d+r)
    (h₁ : N = 4*(4^j*25^d)+s) (h₂ : N = 16*(4^j*25^d)+t) (no3 : ¬3∣r)
    (ok : Clear (r*s*t)) : Clear r ∧ Clear s ∧ Clear t := by
  obtain ⟨rs,rt,st⟩ := three_separated h₀ h₁ h₂ no3
  have both : Separated (r*s) t := by
    rintro p ⟨prime,hp,hrs⟩ ht
    rcases prime_dvd_mul prime hrs with hr | hs
    · exact rt p ⟨prime,hp,hr⟩ ht
    · exact st p ⟨prime,hp,hs⟩ ht
  have pair := clear_left both ok
  exact ⟨clear_left rs pair,
    clear_left (separated_symm rs) (Nat.mul_comm r s ▸ pair),
    clear_left (separated_symm both) (Nat.mul_comm (r*s) t ▸ ok)⟩

/-- Distinct inert factors assigned separately to the three residuals are all
distinct in the combined list. Two per row therefore yield six distinct primes. -/
theorem distinct_factors {N r s t j d : Nat} (h₀ : N = 4^j*25^d+r)
    (h₁ : N = 4*(4^j*25^d)+s) (h₂ : N = 16*(4^j*25^d)+t) (no3 : ¬3∣r)
    {xs ys zs : List Nat} (nx : xs.Nodup) (ny : ys.Nodup) (nz : zs.Nodup)
    (hx : ∀ p ∈ xs, InertFactor p r) (hy : ∀ p ∈ ys, InertFactor p s)
    (hz : ∀ p ∈ zs, InertFactor p t) : (xs++ys++zs).Nodup := by
  obtain ⟨rs,rt,st⟩ := three_separated h₀ h₁ h₂ no3
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨nx,ny,?_⟩, nz, ?_⟩
  · rintro p hpx q hqy rfl
    exact rs p (hx p hpx) (hy p hqy).2.2
  · rintro p hp q hq rfl
    rcases List.mem_append.mp hp with xp | yp
    · exact rt p (hx p xp) (hz p hq).2.2
    · exact st p (hy p yp) (hz p hq).2.2

private theorem clear_mul {r s : Nat} (sep : Separated r s) (hr : Clear r) (hs : Clear s) :
    Clear (r*s) := by
  intro p prime hp k u eqn
  have transfer {a b : Nat} (good : Clear a) (unit : p.Coprime b)
      (fact : a*b=p^(2*k+1)*u) : p∣u := by
    have div : p^(2*k+1) ∣ a*b := ⟨u, fact⟩
    obtain ⟨v, hv⟩ := (unit.pow_left (2*k+1)).dvd_of_dvd_mul_right div
    have pv := good p prime hp k v hv
    rw [hv, Nat.mul_assoc] at fact
    have pos : 0 < p^(2*k+1) := Nat.pow_pos (Nat.lt_trans (by decide) prime.1)
    have uv := Nat.eq_of_mul_eq_mul_left pos fact
    exact uv ▸ (Nat.dvd_trans pv (Nat.dvd_mul_right ..))
  by_cases pdr : p∣r
  · exact transfer hr (unit_of_prime prime (sep p ⟨prime,hp,pdr⟩)) eqn
  · exact transfer hs (unit_of_prime prime pdr) (Nat.mul_comm r s ▸ eqn)

/-- For an arbitrary inert-separated triple, clearing the product is equivalent
to clearing every individual natural factor. -/
theorem separated_product_criterion {r s t : Nat} (rs : Separated r s)
    (rt : Separated r t) (st : Separated s t) :
    Clear (r*s*t) ↔ Clear r ∧ Clear s ∧ Clear t := by
  have both : Separated (r*s) t := by
    rintro p ⟨prime,hp,h⟩ ht
    rcases prime_dvd_mul prime h with a | a
    · exact rt p ⟨prime,hp,a⟩ ht
    · exact st p ⟨prime,hp,a⟩ ht
  constructor
  · intro ok
    have pair := clear_left both ok
    exact ⟨clear_left rs pair,
      clear_left (separated_symm rs) (Nat.mul_comm r s ▸ pair),
      clear_left (separated_symm both) (Nat.mul_comm (r*s) t ▸ ok)⟩
  · rintro ⟨hr,hs,ht⟩
    exact clear_mul both (clear_mul rs hr hs) ht

/-- Separation makes clearing the product equivalent to clearing all three factors. -/
theorem product_criterion {N r s t j d : Nat} (h₀ : N = 4^j*25^d+r)
    (h₁ : N = 4*(4^j*25^d)+s) (h₂ : N = 16*(4^j*25^d)+t) (no3 : ¬3∣r) :
    Clear (r*s*t) ↔ Clear r ∧ Clear s ∧ Clear t := by
  obtain ⟨rs,rt,st⟩ := three_separated h₀ h₁ h₂ no3
  exact separated_product_criterion rs rt st

end SunRayInert
