import Mathlib

/-! Uncompiled exact-arithmetic certificate draft. No root claim.
This uses a single product modulus and a weighted prime-power certificate,
not evaluation of 1361363^680680 as a natural number. -/
namespace W13RoughHalfExponent

def exponent : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * exponent bs + (if b then 1 else 0)

def residue (q M : ℕ) : List Bool → ℕ
  | [] => 1 % M
  | b :: bs => ((residue q M bs)^2 * (if b then q else 1)) % M

theorem residue_sound (q M : ℕ) (bs : List Bool) :
    Nat.ModEq M (q ^ exponent bs) (residue q M bs) := by
  induction bs with
  | nil => simpa [exponent, residue] using (Nat.mod_modEq 1 M).symm
  | cons b bs ih =>
      have h := (ih.mul ih).mul (Nat.ModEq.refl (if b then q else 1))
      have h' := h.trans (Nat.mod_modEq _ M).symm
      cases b <;> simpa [exponent, residue, two_mul, pow_add, pow_two] using h'

def product : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e) :: xs => p^e * product xs

def weight : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_,e) :: xs => (e+1)*weight xs

def check : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,e) :: xs => (decide p.Prime && decide ((p^e).Coprime (product xs))) && check xs

theorem weight_correct (xs : List (ℕ × ℕ)) (h : check xs = true) :
    (product xs).divisors.card = weight xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨p,e⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hp,hcop⟩,ht⟩ := h
    change (p^e * product xs).divisors.card = (e+1)*weight xs
    rw [hcop.card_divisors_mul, Nat.divisors_prime_pow hp, ih ht]
    simp only [Finset.card_map, Finset.card_range]

def oddFactors : List (ℕ × ℕ) :=
  [(3,1), (5,2), (11,2), (23,1), (29,1), (31,2), (41,1), (53,1), (71,1), (89,1), (113,1), (131,1), (137,1), (157,1), (197,1), (239,2), (281,1), (401,1), (421,1), (443,1), (449,1), (521,1), (617,1), (881,1), (911,1), (953,1), (1171,1), (1321,1), (1429,1), (1777,1), (1871,1), (2003,1), (2381,1), (2417,1), (2767,1), (2857,1), (2861,1), (3121,1), (3697,1), (3851,1), (4271,1), (4421,1), (5237,1), (5897,1), (6007,1), (7481,1), (7561,1), (8009,1), (8779,1), (9241,1), (9283,1), (9521,1), (12377,1), (15601,1), (16831,1), (18481,1), (20021,1), (23563,1), (27581,1), (29173,1), (30941,1), (32341,1), (35153,1), (37493,1), (38611,1), (42641,1), (43499,1), (46751,1), (48907,1), (49531,1), (51871,1), (52081,1), (52361,1), (74257,1), (77351,1), (84701,1), (97241,1), (102103,1), (119549,1), (121661,1), (157081,1), (167861,1), (209441,1), (225149,1), (258061,1), (314161,1), (366521,1), (369293,1), (388961,1), (416417,1), (565237,1), (600601,1), (680681,1), (729301,1), (773501,1), (782783,1), (850301,1), (1124653,1), (1178101,1), (1191191,1), (1281281,1), (1431613,1), (1515749,1), (1892441,1), (1921921,1)]

def baseFactors : List (ℕ × ℕ) := (2,5) :: oddFactors
def weightedFactors : List (ℕ × ℕ) := (2,6) :: (1361363,1) :: oddFactors
def bits : List Bool := [false, false, false, true, false, true, true, true, false, true, false, false, false, true, true, false, false, true, false, true]

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem exponent_checked : exponent bits = 680680 := by decide
theorem base_residue : residue 1361363 (product baseFactors) bits = 1 := by decide

theorem base_dvd : product baseFactors ∣ (1361363:ℕ)^680680-1 := by
  have h := residue_sound 1361363 (product baseFactors) bits
  rw [exponent_checked, base_residue] at h
  exact h.symm.dvd'

theorem weighted_prod_eq :
    product weightedFactors = 2*1361363*product baseFactors := by decide

theorem weighted_checked : check weightedFactors = true := by decide
theorem weight_exact : weight weightedFactors = 2875031561317624282594522869792768 := by decide

theorem weighted_count :
    (product weightedFactors).divisors.card = 2875031561317624282594522869792768 := by
  rw [weight_correct _ weighted_checked, weight_exact]

/-- The concrete divisor product divides the actual predecessor, without
any restriction on overlap with the cofactor p. -/
theorem weighted_neighbor_dvd (p : ℕ) :
    product weightedFactors ∣ (2*1361363*p)*((1361363:ℕ)^680680-1) := by
  rw [weighted_prod_eq]
  obtain ⟨c,hc⟩ := base_dvd
  refine ⟨p*c, ?_⟩
  rw [hc]
  ring

theorem small_margin (p : ℕ) (hp : p ≤ 2000000) :
    2*1361363+2+2*1361363*p < 2875031561317624282594522869792768 := by omega

theorem large_margin (p : ℕ) (hp : p ≤ 2111877259274436195632261834) :
    2*1361363+2+2*1361363*p < 5750063122635248565189045739585536 := by omega

/-- The strict endpoint obstruction for any genuine weighted divisor
lower bound. This is independent of the primality of the cofactor. -/
theorem score_bridge {r A n L : ℕ} (hA : 0 < A) (hr : A < r)
    (he : r+2*1361363=n)
    (hl : L ≤ (r-A).divisors.card)
    (hm : 2*1361363+2+A < L) :
    r-A < n ∧ n+2 < r-A+(r-A).divisors.card := by omega

#print axioms residue_sound
#print axioms weight_correct
#print axioms base_dvd
#print axioms weighted_count
#print axioms weighted_neighbor_dvd
#print axioms small_margin
#print axioms large_margin
#print axioms score_bridge

end W13RoughHalfExponent
