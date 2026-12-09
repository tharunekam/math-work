import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace W13AllShiftFactorTaxonomy

-- Algebraic identities for every reducible shift, and for the triple split.
theorem factor_shift (P t : ℤ) :
    452*(504*P^2+1)^2+52-(52+113*t^2) =
      113*(1008*P^2+2-t)*(1008*P^2+2+t) := by ring

theorem triple_shift (P u : ℤ) :
    452*(504*P^2+1)^2+52-(52+113*(2+7*u^2)^2) =
      791*(12*P-u)*(12*P+u)*(1008*P^2+4+7*u^2) := by ring

theorem first_triple (P : ℤ) :
    452*(504*P^2+1)^2+52-9205 =
      (12*P-1)*(7*(12*P+1))*(1008*P^2+11)*113 := by ring

-- Copied from the checked paired divisor argument, also present in SquareResidualWindow.lean.
theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
    2*d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q,rfl⟩ := dvd
  have hd : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at large
  have hq : d < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left d h)) large
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q*·)
  have dis : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have h1 := Nat.pos_of_mem_divisors hy
    have hl : q ≤ q*y := by simpa using Nat.mul_le_mul_left q h1
    omega
  have hsub : d.divisors ∪ B ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with h | h
    · exact (Nat.dvd_of_mem_divisors h).mul_right q
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have bc : B.card=d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hc
  omega

abbrev DA : ℕ := 5*263*9209*9227
abbrev DB : ℕ := 49*9221*9239
abbrev DC : ℕ := 461*709

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem DA_card : DA.divisors.card = 16 := by
  have h1 : Nat.Coprime 5 263 := by decide
  have h2 : Nat.Coprime (5*263) 9209 := by decide
  have h3 : Nat.Coprime (5*263*9209) 9227 := by decide
  unfold DA
  rw [h3.card_divisors_mul,h2.card_divisors_mul,h1.card_divisors_mul]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem DB_card : DB.divisors.card = 12 := by
  have h1 : Nat.Coprime 49 9221 := by decide
  have h2 : Nat.Coprime (49*9221) 9239 := by decide
  unfold DB
  rw [h2.card_divisors_mul,h1.card_divisors_mul]
  decide

theorem DC_card : DC.divisors.card = 4 := by
  have h : Nat.Coprime 461 709 := by decide
  unfold DC
  rw [h.card_divisors_mul]
  decide

-- Bridge to the exact shift budget, with explicit factor and CRT hypotheses.
-- The ordinary proof in README.md verifies these hypotheses for the progression.
theorem separated_failure {m A B C : ℕ}
    (hm : m = A*B*C*113)
    (hab : Nat.Coprime A B) (habc : Nat.Coprime (A*B) C)
    (hcore : Nat.Coprime (A*B*C) 113)
    (ha : DA ∣ A) (hb : DB ∣ B) (hc : DC ∣ C)
    (la : DA*DA < A) (lb : DB*DB < B) (lc : DC*DC < C) :
    9207 < m.divisors.card := by
  have a := divisor_pair_lower ha la
  have b := divisor_pair_lower hb lb
  have c := divisor_pair_lower hc lc
  rw [DA_card] at a
  rw [DB_card] at b
  rw [DC_card] at c
  have d : (113 : ℕ).divisors.card = 2 := by decide
  rw [hm,hcore.card_divisors_mul,habc.card_divisors_mul,hab.card_divisors_mul,d]
  have h := Nat.mul_le_mul_right 2 (Nat.mul_le_mul (Nat.mul_le_mul a b) c)
  exact lt_of_lt_of_le (by decide : 9207 < 2*16*(2*12)*(2*4)*2) h

#print axioms factor_shift
#print axioms triple_shift
#print axioms first_triple
#print axioms separated_failure
end W13AllShiftFactorTaxonomy
