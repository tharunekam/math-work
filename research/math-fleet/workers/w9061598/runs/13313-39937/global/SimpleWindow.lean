prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic

/-! Arithmetic of the unlisted simple-prime window for @ApolloLaboratory's valuation-six case. -/
namespace E1052SimpleWindow

/-- Unused simple sources before the first outsider, plus its only possible new source. -/
def capacity : Nat := 2^13 * 31 * 223 * 607 * 3967

def oddProduct (a b c d : Bool) : Nat :=
  (if a then 31 else 1) * (if b then 223 else 1) *
    (if c then 607 else 1) * (if d then 3967 else 1)

def Supported (q : Nat) : Prop :=
  ∃ k : Fin 14, ∃ a b c d : Bool, q+1 = 2^k.val * oddProduct a b c d

private theorem peel (p n : Nat) (h : ¬p*p ∣ n) :
    ∃ (b : Bool) (m : Nat), n = (if b then p else 1) * m ∧ m ∣ n ∧ ¬p ∣ m := by
  by_cases hp : p ∣ n
  · obtain ⟨m, eq⟩ := hp
    refine ⟨true, m, eq, ⟨p, by simpa [Nat.mul_comm] using eq⟩, ?_⟩
    rintro ⟨d, hd⟩
    apply h
    exact ⟨d, by simp [eq, hd, Nat.mul_assoc]⟩
  · exact ⟨false, n, (Nat.one_mul n).symm, Nat.dvd_refl _, hp⟩

private theorem pure_two {u : Nat} (hu : 0 < u)
    (onlyTwo : ∀ d, 1 < d → d % 2 = 1 → d ∣ u → False) : ∃ k, u = 2^k := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h1 : u = 1
    · exact ⟨0, h1⟩
    by_cases even : u % 2 = 0
    · obtain ⟨v, hv⟩ := Nat.dvd_of_mod_eq_zero even
      have hvpos : 0 < v := by omega
      have hvlt : v < u := by omega
      have dvd : v ∣ u := ⟨2, by simpa [Nat.mul_comm] using hv⟩
      obtain ⟨k, hk⟩ := ih v hvlt hvpos (fun d hd ho hdiv => onlyTwo d hd ho (Nat.dvd_trans hdiv dvd))
      exact ⟨k+1, by rw [hv,hk,Nat.pow_succ,Nat.mul_comm]⟩
    · exact False.elim (onlyTwo u (by omega) (by omega) (Nat.dvd_refl _))

theorem support_of_divisors {q : Nat} (qmax : q < 11629)
    (allOdd : ∀ d, 1 < d → d % 2 = 1 → d ∣ q+1 →
      31 ∣ d ∨ 223 ∣ d ∨ 607 ∣ d ∨ 3967 ∣ d)
    (s31 : ¬31*31 ∣ q+1) (s223 : ¬223*223 ∣ q+1)
    (s607 : ¬607*607 ∣ q+1) (s3967 : ¬3967*3967 ∣ q+1) : Supported q := by
  obtain ⟨a, n1, ha, d1, na⟩ := peel 31 (q+1) s31
  obtain ⟨b, n2, hb, d2, nb⟩ := peel 223 n1 (fun hd => s223 (Nat.dvd_trans hd d1))
  obtain ⟨c, n3, hc, d3, nc⟩ := peel 607 n2 (fun hd => s607 (Nat.dvd_trans hd (Nat.dvd_trans d2 d1)))
  obtain ⟨d, n4, hd, d4, nd⟩ := peel 3967 n3 (fun hdiv =>
    s3967 (Nat.dvd_trans hdiv (Nat.dvd_trans d3 (Nat.dvd_trans d2 d1))))
  have d41 := Nat.dvd_trans d4 (Nat.dvd_trans d3 d2)
  have d40 := Nat.dvd_trans d41 d1
  have hp : 0 < n4 := Nat.pos_of_dvd_of_pos d40 (by omega)
  obtain ⟨k,hk⟩ := pure_two hp (fun t ht hodd hdiv => by
    rcases allOdd t ht hodd (Nat.dvd_trans hdiv d40) with h | h | h | h
    · exact na (Nat.dvd_trans h (Nat.dvd_trans hdiv d41))
    · exact nb (Nat.dvd_trans h (Nat.dvd_trans hdiv (Nat.dvd_trans d4 d3)))
    · exact nc (Nat.dvd_trans h (Nat.dvd_trans hdiv d4))
    · exact nd (Nat.dvd_trans h hdiv))
  have bound : k < 14 := by
    have le : n4 ≤ q+1 := Nat.le_of_dvd (by omega) d40
    rw [hk] at le
    apply Classical.byContradiction
    intro no
    have powle : 2^14 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨⟨k,bound⟩,a,b,c,d,?_⟩
  rw [ha,hb,hc,hd,hk]
  simp only [oddProduct, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

#print axioms support_of_divisors

private def gate (q : Nat) : Bool :=
  decide (2223 ≤ q) && decide (q < 11629) &&
    (q % 2 != 0) && (q % 3 != 0) && (q % 5 != 0)
private def listed (q : Nat) : Bool := (q == 3967) || (q == 7933) || (q == 8191)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem finite_cases : ∀ k : Fin 14, ∀ a b c d : Bool,
    let q := 2^k.val * oddProduct a b c d - 1
    (!gate q || listed q) = true := by decide +kernel

theorem finite_classification {q : Nat} (qmin : 2223 ≤ q) (qmax : q < 11629)
    (supported : Supported q) (h2 : q % 2 ≠ 0) (h3 : q % 3 ≠ 0) (h5 : q % 5 ≠ 0) :
    q = 3967 ∨ q = 7933 ∨ q = 8191 := by
  obtain ⟨k,a,b,c,d,h⟩ := supported
  have verdict := finite_cases k a b c d
  change (!gate (2^k.val * oddProduct a b c d - 1) ||
    listed (2^k.val * oddProduct a b c d - 1)) = true at verdict
  rw [← h] at verdict
  have g : gate q = true := by
    have odd : q % 2 = 1 := by omega
    simp [gate, qmin, qmax, odd, h3, h5]
  simpa [g, listed, or_assoc] using verdict

theorem finite_low_classification {q : Nat} (qmin : 2223 ≤ q) (qmax : q < 5815)
    (supported : Supported q) (h2 : q % 2 ≠ 0) (h3 : q % 3 ≠ 0) (h5 : q % 5 ≠ 0) :
    q = 3967 := by
  rcases finite_classification qmin (by omega) supported h2 h3 h5 with ha | hb | hc <;> omega

/-- Strong induction along odd prime divisors of a simple prime's successor. -/
theorem classification_of_successor_closure
    (simple : Nat → Prop)
    (primeResidues : ∀ q, simple q → 2223 ≤ q → q % 2 ≠ 0 ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0)
    (oneSource : ∀ q, simple q → 2223 ≤ q → q < 11629 →
       (¬31*31 ∣ q+1) ∧ (¬223*223 ∣ q+1) ∧
       (¬607*607 ∣ q+1) ∧ (¬3967*3967 ∣ q+1))
    (successor : ∀ q, simple q → 2223 ≤ q → q < 11629 →
       ∀ d, 1 < d → d % 2 = 1 → d ∣ q+1 →
       ∃ r, r ∣ d ∧ (r = 31 ∨ r = 223 ∨ r = 607 ∨
         (2223 ≤ r ∧ r < 5815 ∧ r < q ∧ simple r)))
    (q : Nat) (member : simple q) (lo : 2223 ≤ q) (hi : q < 11629) :
    q = 3967 ∨ q = 7933 ∨ q = 8191 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    obtain ⟨h2,h3,h5⟩ := primeResidues q member lo
    obtain ⟨sq1,sq2,sq3,sq4⟩ := oneSource q member lo hi
    apply finite_classification lo hi _ h2 h3 h5
    apply support_of_divisors hi _ sq1 sq2 sq3 sq4
    intro d hd odd divides
    obtain ⟨r,rd,hr⟩ := successor q member lo hi d hd odd divides
    rcases hr with rfl | rfl | rfl | ⟨rlo,rsmall,rlt,rmem⟩
    · exact Or.inl rd
    · exact Or.inr (Or.inl rd)
    · exact Or.inr (Or.inr (Or.inl rd))
    · have classification := ih r rlt rmem rlo (by omega)
      have eq : r = 3967 := by rcases classification with h | h | h <;> omega
      exact Or.inr (Or.inr (Or.inr (eq ▸ rd)))

#print axioms classification_of_successor_closure

theorem incompatible_three :
    ¬ (4194304 * ((3967+1)*(7933+1)*(8191+1)) <
        4196191 * (3967*7933*8191)) := by decide +kernel

theorem floor_after_3967_7933 (q : Nat)
    (budget : 4194304 * ((3967+1)*(7933+1)*(q+1)) < 4196191 * (3967*7933*q)) :
    13947 ≤ q := by omega

theorem floor_after_3967_8191 (q : Nat)
    (budget : 4194304 * ((3967+1)*(8191+1)*(q+1)) < 4196191 * (3967*8191*q)) :
    13215 ≤ q := by omega

#print axioms finite_classification
#print axioms incompatible_three
#print axioms floor_after_3967_7933
#print axioms floor_after_3967_8191
end E1052SimpleWindow
