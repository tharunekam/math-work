import Mathlib

/-!
Independent W99 rank-budget bridge.  The small-prime ranks and supplier minima
are antecedents: do not confuse this file with the full registered theorem.
Credits: W43 finite search, @nocluetoday (#52334), @PianothShaveck (#40581),
@alanaut24 next-prime split, W99 HardPrefix (47496363052) and PrefixSupplierBounds
(17f6aa89ecb0456290ceee9e82fdf0174eb7ee58).
-/
namespace W99.RankBudget
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def mask {n : Nat} (a b c d i : Fin n) : Nat :=
  (if a = i then 1 else 0) + (if b = i then 2 else 0) +
  (if c = i then 4 else 0) + (if d = i then 8 else 0)

def lower {n : Nat} (rank minima : List Nat) (a b c d i : Fin n) : Nat :=
  max (rank[i.val]?.getD 0) (minima[mask a b c d i]?.getD 0)

def succProd {n : Nat} (r : Fin n → Nat) : Nat := ∏ i, (r i + 1)
def prod {n : Nat} (r : Fin n → Nat) : Nat := ∏ i, r i

theorem ratio_mono {n : Nat} {r l : Fin n → Nat} (h : ∀ i, l i ≤ r i) :
    succProd r * prod l ≤ succProd l * prod r := by
  unfold succProd prod
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro i _
  simp only [Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm (r i) (l i)]
  exact Nat.add_le_add_left (h i) _

theorem prune {n C D : Nat} {r l : Fin n → Nat}
    (h : ∀ i, l i ≤ r i) (positive : ∀ i, 0 < r i)
    (cert : D * succProd l < C * prod l)
    (target : C * prod r ≤ D * succProd r) : False := by
  have hp : 0 < prod r := by
    unfold prod
    exact Finset.prod_pos (fun i _ => positive i)
  have contradiction : C * prod r * prod l < C * prod r * prod l := by
    calc
      _ ≤ D * succProd r * prod l := Nat.mul_le_mul_right _ target
      _ = D * (succProd r * prod l) := by ac_rfl
      _ ≤ D * (succProd l * prod r) := Nat.mul_le_mul_left _ (ratio_mono h)
      _ = (D * succProd l) * prod r := by ac_rfl
      _ < (C * prod l) * prod r := Nat.mul_lt_mul_of_pos_right cert hp
      _ = _ := by ac_rfl
  exact (Nat.lt_irrefl _) contradiction

def rank37 : List Nat := [43,47,61,71,73]
def min37 : List Nat :=
  [0,43,103,571,61,4091,2417,26597,73,1627,3847,21163,2293,454211,178931,1968251]
def rank43 : List Nat := [47,61,71,103,113,127]
def min43 : List Nat :=
  [0,103,113,1481,61,2417,3533,15313,257,1117,9803,84967,10663,207947,1823543,40168621]

/-- Every assignment of the four coefficient primes to at most three
ordered suppliers is too small in the 37-present state. -/
theorem screen37_3 : ∀ a b c d : Fin 3,
    1000 * succProd (lower rank37 min37 a b c d) <
    1055 * prod (lower rank37 min37 a b c d) := by decide +kernel

/-- Every assignment of the four coefficient primes to four ordered
support members is too small in the 43-present state. -/
theorem screen43_4 : ∀ a b c d : Fin 4,
    1000 * succProd (lower rank43 min43 a b c d) <
    1059 * prod (lower rank43 min43 a b c d) := by decide +kernel

theorem screen37_1 : ∀ a b c d : Fin 1,
    1000 * succProd (lower rank37 min37 a b c d) <
    1055 * prod (lower rank37 min37 a b c d) := by decide +kernel
theorem screen37_2 : ∀ a b c d : Fin 2,
    1000 * succProd (lower rank37 min37 a b c d) <
    1055 * prod (lower rank37 min37 a b c d) := by decide +kernel
theorem screen43_1 : ∀ a b c d : Fin 1,
    1000 * succProd (lower rank43 min43 a b c d) <
    1059 * prod (lower rank43 min43 a b c d) := by decide +kernel
theorem screen43_2 : ∀ a b c d : Fin 2,
    1000 * succProd (lower rank43 min43 a b c d) <
    1059 * prod (lower rank43 min43 a b c d) := by decide +kernel
theorem screen43_3 : ∀ a b c d : Fin 3,
    1000 * succProd (lower rank43 min43 a b c d) <
    1059 * prod (lower rank43 min43 a b c d) := by decide +kernel

theorem no_three37 {r : Fin 3 → Nat} (a b c d : Fin 3)
    (h : ∀ i, lower rank37 min37 a b c d i ≤ r i)
    (positive : ∀ i, 0 < r i)
    (target : 1055 * prod r ≤ 1000 * succProd r) : False :=
  prune h positive (screen37_3 a b c d) target

theorem no_four43 {r : Fin 4 → Nat} (a b c d : Fin 4)
    (h : ∀ i, lower rank43 min43 a b c d i ≤ r i)
    (positive : ∀ i, 0 < r i)
    (target : 1059 * prod r ≤ 1000 * succProd r) : False :=
  prune h positive (screen43_4 a b c d) target

/-- The exact residual balance implies the weaker ratio threshold for
t = 2^a ≥ 2048.  This calculation has no division or rounding. -/
theorem threshold37 {t : Nat} (ht : 2048 ≤ t) :
    1055 * 4194304 * (t+1) ≤ 1000 * 4428567 * t := by omega
theorem threshold43 {t : Nat} (ht : 2048 ≤ t) :
    1059 * 8388608 * (t+1) ≤ 1000 * 8889777 * t := by omega

/-- Generic division-free transfer of a scalar threshold through the
normalized balance. The full support enumeration supplies P and Q. -/
theorem target_from_balance {A C D K t P Q : Nat}
    (hpos : 0 < A * (t+1))
    (threshold : C * (A * (t+1)) ≤ D * (t*K))
    (balance : A * (t+1) * P = t*K*Q) : C*Q ≤ D*P := by
  by_contra! bad
  have strict := Nat.mul_lt_mul_of_pos_left bad hpos
  have weak : (A*(t+1))*(C*Q) ≤ (A*(t+1))*(D*P) := by
    calc
      _ = (C*(A*(t+1)))*Q := by ac_rfl
      _ ≤ (D*(t*K))*Q := Nat.mul_le_mul_right Q threshold
      _ = D*(t*K*Q) := by ac_rfl
      _ = D*(A*(t+1)*P) := by rw [balance]
      _ = _ := by ac_rfl
  exact (Nat.not_lt_of_ge weak) strict

#print axioms target_from_balance
#print axioms ratio_mono
#print axioms prune
#print axioms screen37_1
#print axioms screen37_2
#print axioms screen37_3
#print axioms screen43_1
#print axioms screen43_2
#print axioms screen43_3
#print axioms screen43_4
#print axioms no_three37
#print axioms no_four43
#print axioms threshold37
#print axioms threshold43
/-! The scalar 2^a+1 may itself supply coefficient primes. In the
37-present state only 11 can do so for odd a. In the 43-present state
19 and 43 can do so. These alternatives must not be omitted. -/
def lowerCodes {n : Nat} (rank minima : List Nat) (a b c d : Nat) (i : Fin n) : Nat :=
  max (rank[i.val]?.getD 0)
    (minima[(if a = i.val then 1 else 0) + (if b = i.val then 2 else 0) +
      (if c = i.val then 4 else 0) + (if d = i.val then 8 else 0)]?.getD 0)

/-- The extra index 3 means 11 was supplied by the scalar. -/
theorem screen37_mixed3 : ∀ (a : Fin 4) (b c d : Fin 3),
    1000 * succProd (lowerCodes rank37 min37 a.val b.val c.val d.val : Fin 3 → Nat) <
    1055 * prod (lowerCodes rank37 min37 a.val b.val c.val d.val : Fin 3 → Nat) := by
  decide +kernel

/-- In the 43-present state, 43 may be supplied by the scalar. The 19
scalar case is discharged separately by the ternary valuation budget. -/
theorem screen43_mixed4_no19 : ∀ (a b c : Fin 4) (d : Fin 5),
    1000 * succProd (lowerCodes rank43 min43 a.val b.val c.val d.val : Fin 4 → Nat) <
    1059 * prod (lowerCodes rank43 min43 a.val b.val c.val d.val : Fin 4 → Nat) := by
  decide +kernel

/-- If 19 divides the scalar, the exponent is 9 mod 18, hence the scalar
already uses all three powers of 3. In that case every residual successor
is prime to 3. The weaker rank vector [61,103,103,103] already suffices
for the four-member bound (the rank derivation remains an antecedent). -/
def rank43_scalar19 (i : Fin 4) : Nat := if i.val = 0 then 61 else 103

theorem screen43_scalar19 :
    1000 * succProd rank43_scalar19 < 1059 * prod rank43_scalar19 := by decide +kernel

theorem no_four43_scalar19 {r : Fin 4 → Nat}
    (h : ∀ i, rank43_scalar19 i ≤ r i)
    (positive : ∀ i, 0 < r i)
    (target : 1059 * prod r ≤ 1000 * succProd r) : False :=
  prune h positive screen43_scalar19 target

/-- Exact finite odd-residue checks used by the scalar split. The modular
period reduction for arbitrary a is an integration obligation. -/
theorem odd_no13 : ∀ i : Fin 12, i.val % 2 = 1 → (2^i.val+1)%13 ≠ 0 := by decide +kernel
theorem odd_no31 : ∀ i : Fin 10, i.val % 2 = 1 → (2^i.val+1)%31 ≠ 0 := by decide +kernel
theorem odd_no37 : ∀ i : Fin 36, i.val % 2 = 1 → (2^i.val+1)%37 ≠ 0 := by decide +kernel
theorem scalar19_residue : ∀ i : Fin 18, (2^i.val+1)%19 = 0 → i.val = 9 := by decide +kernel
theorem scalar27_period : 2^18 % 27 = 1 ∧ (2^9+1)%27 = 0 := by decide +kernel

#print axioms screen37_mixed3
#print axioms screen43_mixed4_no19
#print axioms screen43_scalar19
#print axioms no_four43_scalar19
#print axioms odd_no13
#print axioms odd_no31
#print axioms odd_no37
#print axioms scalar19_residue
#print axioms scalar27_period

/-- Reduce an arbitrary power to a checked modular period. -/
theorem power_period {q period : Nat} (hq : 1 < q)
    (hp : 2^period % q = 1) (a : Nat) :
    2^a % q = 2^(a%period) % q := by
  have hpow (k : Nat) : (2^period)^k % q = 1 := by
    rw [Nat.pow_mod, hp, one_pow, Nat.mod_eq_of_lt hq]
  calc
    _ = 2^(period*(a/period)+a%period) % q := by
      rw [Nat.div_add_mod]
    _ = ((2^period)^(a/period)*2^(a%period)) % q := by rw [pow_add,pow_mul]
    _ = (((2^period)^(a/period))%q * (2^(a%period))%q)%q := by
      rw [Nat.mul_mod]
    _ = _ := by rw [hpow,one_mul,Nat.mod_mod]

theorem successor_period {q period : Nat} (hq : 1 < q)
    (hp : 2^period % q = 1) (a : Nat) :
    (2^a+1)%q = (2^(a%period)+1)%q := by
  calc
    _ = (2^a % q + 1%q)%q := Nat.add_mod _ _ _
    _ = (2^(a%period)%q + 1%q)%q := by rw [power_period hq hp]
    _ = _ := (Nat.add_mod _ _ _).symm

theorem no_scalar13 {a : Nat} (ha : a%2=1) : ¬ 13 ∣ 2^a+1 := by
  intro h
  have hmod := Nat.mod_eq_zero_of_dvd h
  rw [successor_period (q:=13) (period:=12) (by decide) (by decide +kernel)] at hmod
  have hr : a%12 < 12 := Nat.mod_lt _ (by decide)
  have hodd : a%12%2=1 := by omega
  exact odd_no13 ⟨a%12,hr⟩ hodd hmod

theorem no_scalar31 {a : Nat} (ha : a%2=1) : ¬ 31 ∣ 2^a+1 := by
  intro h
  have hmod := Nat.mod_eq_zero_of_dvd h
  rw [successor_period (q:=31) (period:=10) (by decide) (by decide +kernel)] at hmod
  have hr : a%10 < 10 := Nat.mod_lt _ (by decide)
  have hodd : a%10%2=1 := by omega
  exact odd_no31 ⟨a%10,hr⟩ hodd hmod

theorem no_scalar37 {a : Nat} (ha : a%2=1) : ¬ 37 ∣ 2^a+1 := by
  intro h
  have hmod := Nat.mod_eq_zero_of_dvd h
  rw [successor_period (q:=37) (period:=36) (by decide) (by decide +kernel)] at hmod
  have hr : a%36 < 36 := Nat.mod_lt _ (by decide)
  have hodd : a%36%2=1 := by omega
  exact odd_no37 ⟨a%36,hr⟩ hodd hmod

theorem scalar19_implies27 {a : Nat} (h : 19 ∣ 2^a+1) : 27 ∣ 2^a+1 := by
  have hmod := Nat.mod_eq_zero_of_dvd h
  rw [successor_period (q:=19) (period:=18) (by decide) (by decide +kernel)] at hmod
  have hr : a%18 < 18 := Nat.mod_lt _ (by decide)
  have ha : a%18=9 := scalar19_residue ⟨a%18,hr⟩ hmod
  apply Nat.dvd_of_mod_eq_zero
  rw [successor_period (q:=27) (period:=18) (by decide) scalar27_period.1,ha]
  exact scalar27_period.2

#print axioms power_period
#print axioms successor_period
#print axioms no_scalar13
#print axioms no_scalar31
#print axioms no_scalar37
#print axioms scalar19_implies27

/-- In the actual normalized balance each odd coefficient prime is
supplied either by the scalar or by a residual successor. -/
theorem coefficient_supply {a c K q : Nat} {S : Finset Nat}
    (hq : q.Prime) (hq2 : q ≠ 2) (hqK : q ∣ K)
    (E : 2^c*(2^a+1)*(∏ p ∈ S, (p+1)) = 2^a*K*(∏ p ∈ S,p)) :
    q ∣ 2^a+1 ∨ ∃ r ∈ S, q ∣ r+1 := by
  have hr : q ∣ 2^a*K*(∏ p ∈ S,p) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqK _) _
  rw [← E] at hr
  rcases hq.dvd_mul.mp hr with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · exact False.elim (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow h)))
    · exact Or.inl h
  · exact Or.inr ((Prime.dvd_finsetProd_iff hq.prime _).mp h)

/-- If 19 is supplied by the scalar, 27 is already supplied by the scalar.
The right-hand side has exactly 27 in its ternary factor. No successor
of a residual prime can supply any further 3. -/
theorem scalar19_forbids_three {a : Nat} {S : Finset Nat}
    (hS : ∀ p ∈ S, p.Prime ∧ 44 ≤ p)
    (E : 2^23*(2^a+1)*(∏ p ∈ S,(p+1)) = 2^a*8889777*(∏ p ∈ S,p))
    (h19 : 19 ∣ 2^a+1) {r : Nat} (hr : r ∈ S) : ¬ 3 ∣ r+1 := by
  intro h3
  have hsprod : r+1 ∣ ∏ p ∈ S,(p+1) :=
    Finset.dvd_prod_of_mem (fun p => p+1) hr
  have hd : 27*3 ∣ (2^a+1)*(∏ p ∈ S,(p+1)) :=
    mul_dvd_mul (scalar19_implies27 h19) (dvd_trans h3 hsprod)
  have he : 27*3 ∣ 2^23*(2^a+1)*(∏ p ∈ S,(p+1)) := by
    convert dvd_mul_of_dvd_right hd (2^23) using 1 <;> ac_rfl
  rw [E] at he
  have hrewrite : 2^a*8889777*(∏ p ∈ S,p) =
      27*(2^a*329251*(∏ p ∈ S,p)) := by ring
  rw [hrewrite] at he
  have hbad : 3 ∣ 2^a*329251*(∏ p ∈ S,p) :=
    Nat.dvd_of_mul_dvd_mul_left (by decide) he
  rcases Nat.prime_three.dvd_mul.mp hbad with h | h
  · rcases Nat.prime_three.dvd_mul.mp h with h | h
    · have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    · exact (by decide : ¬ 3 ∣ 329251) h
  · obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hS p hp).1).mp hd
    have hf := (hS p hp).2
    omega

#print axioms coefficient_supply
#print axioms scalar19_forbids_three

end W99.RankBudget
