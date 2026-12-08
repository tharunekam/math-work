import WitegFiniteAbundance

/-! The residual product itself enforces the four spent-prime tests, both
at the root and after a slab transition. No new factorization of the
fixed seven small prime successors is needed at a child. -/
namespace WitegSaturatedLedger

private theorem small_coprime_product {r L : Nat} {resources : List Nat}
    (pos : 0 < r) (small : r < L) (large : ∀ q ∈ resources, L ≤ q)
    (prime : ∀ q ∈ resources, ∀ d, d ∣ q → d = 1 ∨ d = q) :
    Nat.Coprime r resources.prod := by
  have h := WitegFiniteAbundance.costs_coprime_vertices (costs := [r])
    (L := L) (vertices := resources) (by simpa using And.intro pos small) large prime
  simpa using h

private theorem mem_dvd_prod {xs : List Nat} {d : Nat} (hd : d ∈ xs) : d ∣ xs.prod := by
  induction xs with
  | nil => simp at hd
  | cons x xs ih =>
    rcases List.mem_cons.mp hd with e | hx
    · subst x
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hx) (Nat.dvd_mul_left _ _)

/-- Any odd divisor between 2 and 30 that is coprime to the stripped bases
is absent from every successor as soon as all resources are primes at least
31. In particular this applies to 3, 5, 7 and 19 simultaneously. -/
theorem no_small_divisor {w z r : Nat} {tags pending : List Nat} {d : Nat → Nat}
    (rlo : 1 < r) (rhi : r < 31) (odd : Nat.Coprime r 2)
    (bases : ∀ q ∈ [w,z], 31 ≤ q)
    (basePrime : ∀ q ∈ [w,z], ∀ a, a ∣ q → a = 1 ∨ a = q)
    (large : ∀ q ∈ tags ++ pending, 31 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ a, a ∣ q → a = 1 ∨ a = q)
    (ledger : (pending.map d).prod ∣ tags.prod * pending.prod)
    {p k i j : Nat} (hp : p ∈ pending)
    (form : p+1 = (2^k * w^i * z^j) * d p) : ¬r ∣ p+1 := by
  have oneBase (q : Nat) (hq : q ∈ [w,z]) : Nat.Coprime r q := by
    have hc := small_coprime_product (resources := [q]) (L := 31)
      (show 0 < r by omega) rhi (by simpa using bases q hq) (by simpa using basePrime q hq)
    simpa using hc
  have cof : Nat.Coprime r (2^k * w^i * z^j) :=
    ((odd.pow_right k).mul_right ((oneBase w (by simp)).pow_right i)).mul_right
      ((oneBase z (by simp)).pow_right j)
  have resource := small_coprime_product (show 0 < r by omega) rhi large prime
  rw [List.prod_append] at resource
  intro divides
  rw [form] at divides
  have cost := cof.dvd_of_dvd_mul_left divides
  have used := mem_dvd_prod (List.mem_map.mpr ⟨p, hp, rfl⟩ : d p ∈ pending.map d)
  have paid := Nat.dvd_trans (Nat.dvd_trans cost used) ledger
  have one := Nat.dvd_gcd (Nat.dvd_refl r) paid
  rw [show Nat.gcd r (tags.prod * pending.prod) = 1 from resource] at one
  have := Nat.eq_one_of_dvd_one one
  omega

end WitegSaturatedLedger
