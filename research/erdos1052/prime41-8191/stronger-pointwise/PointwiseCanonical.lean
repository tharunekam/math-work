import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Force8191Exponent
import Force8191SupplierStrengthening

namespace Erdos1052.Force8191Pointwise

/-- Keep the binary congruence with no further exponent hypothesis. -/
def Statement : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 41) →
    padicValNat 2 n % 4 = 2 →
    13 ∣ n → 127 ∣ n → 163 ∣ n → 1303 ∣ n → 3301 ∣ n → 3361 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q ≤ 5641 → q ≠ 2 → q ≠ 41 →
      q ∈ ([3, 5, 7, 13, 127, 163, 1303, 3301, 3361] : List ℕ)) →
    8191 ∣ n

private theorem primeThrough58 {p : ℕ} (hp : 2 ≤ p) (bound : Nat.sqrt p < 59)
    (table : (List.range 59).all (fun d => decide (d<2 ∨ p%d≠0)) = true) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp, ?_⟩
  intro d two small dv
  have checked := of_decide_eq_true (List.all_eq_true.mp table d
    (List.mem_range.mpr (Nat.lt_of_le_of_lt small bound)))
  exact checked.elim (by omega) (fun fail => fail (Nat.mod_eq_zero_of_dvd dv))

/-- Under the repeated-41 and small-prime hypotheses, the binary congruence
already forces 8191 to divide n. -/
theorem forced : Statement := by
  intro n hn hs ha h13 h127 h163 h1303 h3301 h3361 hsmall
  classical
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  obtain ⟨h41n,hsimp⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' hs
  have prime41 : Nat.Prime 41 := by decide +kernel
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨prime41,h41n,hn.2.ne'⟩)
    (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨ch,seed,uniq,blocked,_,sq,repeatedClosure,repeatedExclusive⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=n.factorization 41) prime41) E
  have mem {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h41 : p≠41) (hd : p∣n) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩,
      by simpa only [Finset.mem_singleton] using h41⟩
  have ord (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p∉({41}:Finset ℕ) ∧ p∣n := by
    obtain ⟨hr,h41⟩ := Finset.mem_filter.mp hp
    obtain ⟨h2,hN⟩ := Finset.mem_erase.mp hr
    exact ⟨(Nat.mem_primeFactors.mp hN).1,h2,h41,(Nat.mem_primeFactors.mp hN).2.1⟩
  have m5 : 5∈P := seed 5 (by decide +kernel) (by decide) (by decide) (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha)
  have threeExcluded : ¬ 3 ∣ 1 + 41^(n.factorization 41) := by
    intro dv
    exact repeatedExclusive 3 (by decide +kernel) (by decide) (by decide) dv 5 m5 (by decide)
  have twentyNineExcluded : ¬ 29 ∣ 1 + 41^(n.factorization 41) := by
    intro dv
    have qP : 29 ∈ P := repeatedClosure 29 (by decide +kernel) (by decide) (by decide) dv
    have h29 := hsmall 29 (by decide +kernel) (ord 29 qP).2.2.2 (by decide) (by decide) (by decide)
    exact (by decide : (29:ℕ) ∉ ([3,5,7,13,127,163,1303,3301,3361] : List ℕ)) h29
  have he := Force8191Exponent.four_le (n.factorization 41)
    (prime41.factorization_pos_of_dvd hn.2.ne' h41n) threeExcluded twentyNineExcluded
  have m3 : 3∈P := ch 3 (by decide +kernel) (by decide) (by decide) 5 m5 (by decide)
  have m13 := mem (by decide +kernel) (by decide) (by decide) h13
  have m7 : 7∈P := ch 7 (by decide +kernel) (by decide) (by decide) 13 m13 (by decide)
  have m127 := mem (primeThrough58 (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) h127
  have m163 := mem (primeThrough58 (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) h163
  have m1303 := mem (primeThrough58 (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) h1303
  have m3301 := mem (primeThrough58 (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) h3301
  have m3361 := mem (primeThrough58 (by decide) (by decide +kernel) (by decide +kernel)) (by decide) (by decide) h3361
  have member {p : ℕ} : p ∈ P.toList ↔ p∈P := Finset.mem_toList
  have primeEquiv (p : ℕ) : p.Prime ↔ Force8191TerminalPowers.PrimeByDivisors p := Nat.prime_def
  apply Force8191SupplierStrengthening.forced P.toList P.nodup_toList _ _ _ _ _ _ _ _ ha he
  · intro p hp
    obtain ⟨prime,ne,_,dv⟩ := ord p (member.mp hp)
    exact ⟨(primeEquiv p).mp prime,ne,dv⟩
  · intro p hp
    apply member.mpr
    simp only [Force8191Euler.core,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · simpa only [Force8191Euler.eulerNum,Finset.prod_map_toList,Finset.prod_toList,P] using E
  · intro p hp hle
    obtain ⟨prime,ne,h41,dv⟩ := ord p (member.mp hp)
    exact hsmall p prime dv hle ne (by simpa only [Finset.mem_singleton] using h41)
  · intro q prime h2 h41 p hp dv
    exact member.mpr (ch q ((primeEquiv q).mpr prime) h2
      (by simpa only [Finset.mem_singleton] using h41) p (member.mp hp) dv)
  · intro q hq p hp r hr
    obtain ⟨prime,ne,h41,_⟩ := ord q (member.mp hq)
    exact uniq q prime ne h41 p (member.mp hp) r (member.mp hr)
  · intro q hq seedD p hp
    obtain ⟨prime,ne,h41,_⟩ := ord q (member.mp hq)
    exact blocked q prime ne h41 seedD p (member.mp hp)
  · intro q hq p hp
    obtain ⟨prime,ne,h41,_⟩ := ord q (member.mp hq)
    exact sq q prime ne h41 p (member.mp hp)


end Erdos1052.Force8191Pointwise
