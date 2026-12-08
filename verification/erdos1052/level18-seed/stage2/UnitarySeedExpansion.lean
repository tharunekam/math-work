import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
import FourOrdinarySeeds
import PrimeSeedChild
import SeedExpansion

/-! Ordinary children of distinct seeds have distinct suppliers in a unitary perfect number. -/
namespace UnitarySeedExpansion

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf single_dvd pair_dvd odd_dvd fac_one)

/-- The source is a prime factor of n. Its unitary-divisor-sum component supplies the target. -/
def Supplies (n p r : ℕ) : Prop :=
  p ∈ n.primeFactors ∧ r ∣ 1 + p ^ n.factorization p

/-- An ordinary odd prime factor in the branch where 53 is the unique repeated odd prime. -/
def Ordinary (n p : ℕ) : Prop := p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ∣ n

/-- The source and target layers together are duplicate-free and consist of actual prime
divisors of n. Both directions of the selected supplier relation are recorded. -/
def Expanded (n : ℕ) (seeds : List ℕ) : Prop :=
  ∃ children : List ℕ, children.length = seeds.length ∧
    (seeds ++ children).Nodup ∧ (seeds ++ children).length = 2 * seeds.length ∧
    (∀ p ∈ seeds ++ children, Ordinary n p) ∧
    (∀ q ∈ seeds, ∃ c ∈ children, Supplies n q c) ∧
    (∀ c ∈ children, ∃ q ∈ seeds, Supplies n q c)

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)

include h in
theorem target_dvd {p r : ℕ} (rp : r.Prime) (r2 : r ≠ 2)
    (edge : Supplies n p r) : r ∣ n :=
  odd_dvd ((Nat.coprime_primes rp Nat.prime_two).mpr r2)
    (edge.2.trans (single_dvd h edge.1))

include h unique in
theorem unique_supplier {p s r : ℕ} (ord : Ordinary n r)
    (left : Supplies n p r) (right : Supplies n s r) : p = s := by
  by_contra distinct
  have both : r ^ 2 ∣ (1 + p ^ n.factorization p) * (1 + s ^ n.factorization s) := by
    simpa only [sq] using mul_dvd_mul left.2 right.2
  have squared : r ^ 2 ∣ n :=
    odd_dvd (((Nat.coprime_primes ord.1 Nat.prime_two).mpr ord.2.1).pow_left 2)
      (both.trans (pair_dvd h left.1 right.1 distinct))
  exact ord.2.2.1 ((unique r).mp ⟨ord.1, ord.2.1, squared⟩)

include h unique in
theorem expand (j : ℕ) (seeds : List ℕ) (distinct : seeds.Nodup)
    (info : ∀ q ∈ seeds, q.Prime ∧ q ≠ 2 ∧ q ≠ 53 ∧ q ∣ (53 ^ (2 ^ (j+4))) ^ 3 + 1)
    (source : ∀ q ∈ seeds, Supplies n 53 q) : Expanded n seeds := by
  have listed (q : ℕ) (hq : q ∈ seeds) : Ordinary n q :=
    ⟨(info q hq).1, (info q hq).2.1, (info q hq).2.2.1,
      target_dvd h (info q hq).1 (info q hq).2.1 (source q hq)⟩
  have child (q : ℕ) (hq : q ∈ seeds) : ∃ c, Ordinary n c ∧ Supplies n q c := by
    obtain ⟨qp, q2, q53, root⟩ := info q hq
    obtain ⟨c, cp, c2, c53, divisor⟩ := PrimeSeedChild.exists_ordinary_successor j qp q2 root
    have member := mem_pf h.2.ne' qp (listed q hq).2.2.2
    have exponent := fac_one h.2.ne' unique member q2 q53
    have edge : Supplies n q c := ⟨member, by
      simpa only [exponent, pow_one, Nat.add_comm 1] using divisor⟩
    exact ⟨c, ⟨cp, c2, c53, target_dvd h cp c2 edge⟩, edge⟩
  obtain ⟨children, count, nodup, twice, forward, backward⟩ :=
    SeedExpansion.two_layer_support seeds distinct source
      (fun q hq => (info q hq).2.2.1) child (unique_supplier h unique)
  refine ⟨children, count, nodup, twice, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with hs | hc
    · exact listed p hs
    · exact (backward p hc).1
  · intro q hq
    obtain ⟨c, hc, _, edge⟩ := forward q hq
    exact ⟨c, hc, edge⟩
  · intro c hc
    exact (backward c hc).2

private theorem component_dvd {e m : ℕ} (level : e % (2*m) = m) :
    53^m + 1 ∣ 1 + 53^e := by
  simpa only [Nat.add_comm 1] using FourOrdinarySeeds.at_level level

set_option exponentiation.threshold 800000 in
private theorem level18_cube :
    53^786432 + 1 = (53^(2^(14+4)))^3 + 1 := by
  rw [show (786432 : ℕ) = 2^(14+4)*3 by decide, Nat.pow_mul]

include h unique in
/-- At exact odd multiples of 3·2¹⁸ in the exponent of 53, every listed odd prime
dividing the cubic seed sum has an ordinary child in n. The union doubles its size. -/
theorem level18_expand (level : n.factorization 53 % (2*786432) = 786432)
    (seeds : List ℕ) (distinct : seeds.Nodup)
    (info : ∀ q ∈ seeds, q.Prime ∧ q ≠ 2 ∧ q ≠ 53 ∧ q ∣ 53^786432+1) :
    Expanded n seeds := by
  have source53 : 53 ∈ n.primeFactors := mem_pf h.2.ne' (by norm_num : Nat.Prime 53)
    ((by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2)
  apply expand h unique 14 seeds distinct
  · intro q hq
    obtain ⟨prime, odd, other, root⟩ := info q hq
    exact ⟨prime, odd, other, level18_cube ▸ root⟩
  · intro q hq
    exact ⟨source53, (info q hq).2.2.2.trans (component_dvd level)⟩

end UnitarySeedExpansion
