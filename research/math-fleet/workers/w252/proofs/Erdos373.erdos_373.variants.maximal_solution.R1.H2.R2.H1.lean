import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic

-- Credit: @tharunekam

/-!
The two largest factors are consecutive 5-smooth numbers. One is a prime power
because their prime supports are disjoint. Lifting the exponent at the other
primes bounds its exponent and reduces the remaining classification to a finite
table. This gives a direct proof of the five-smooth case of Størmer's theorem.
The registered reduction is due to @Alewawa, following @Andyi955's ancestor.
-/

namespace OMA.E373Smooth

/-- Coprime consecutive integers supported on three primes cannot both have
two distinct prime factors. Both integers exceed one, so a singleton support
gives a positive power of a prime. -/
theorem neighbour_power {n : ℕ} (hn : 16 < n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n * (n - 1) → q ≤ 5) :
    IsPrimePow n ∨ IsPrimePow (n - 1) := by
  have hc : n.Coprime (n-1) :=
    (Nat.coprime_self_sub_right (by omega : 1≤n)).mpr n.coprime_one_right
  have small : ∀ x : Fin 6, x.val.Prime → x.val ∈ ({2,3,5} : Finset ℕ) := by
    decide +kernel
  have sub : n.primeFactors ∪ (n-1).primeFactors ⊆ ({2,3,5} : Finset ℕ) := by
    intro q hq
    have facts : q.Prime ∧ q ∣ n*(n-1) := by
      rcases Finset.mem_union.mp hq with left | right
      · exact ⟨Nat.prime_of_mem_primeFactors left,
          Nat.dvd_trans (Nat.dvd_of_mem_primeFactors left) (Nat.dvd_mul_right _ _)⟩
      · exact ⟨Nat.prime_of_mem_primeFactors right,
          Nat.dvd_trans (Nat.dvd_of_mem_primeFactors right) (Nat.dvd_mul_left _ _)⟩
    have h := hs q facts.1 facts.2
    exact small ⟨q,by omega⟩ facts.1
  have total := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint hc.disjoint_primeFactors] at total
  have size : ({2,3,5} : Finset ℕ).card=3 := by decide +kernel
  rw [size] at total
  have left : 0<n.primeFactors.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have right : 0<(n-1).primeFactors.card := Finset.card_pos.mpr
    (Nat.nonempty_primeFactors.mpr (by omega))
  rw [isPrimePow_iff_card_primeFactors_eq_one, isPrimePow_iff_card_primeFactors_eq_one]
  omega

end OMA.E373Smooth

namespace OMA.E373Smooth

private theorem prime_le_five {p : ℕ} (hp : p.Prime) (h : p ≤ 5) :
    p = 2 ∨ p = 3 ∨ p = 5 := by
  have table : ∀ n : Fin 6, n.val.Prime → n.val = 2 ∨ n.val = 3 ∨ n.val = 5 := by decide +kernel
  exact table ⟨p, by omega⟩ hp

private theorem mod_facts {p q : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5)
    (hq : q = 2 ∨ q = 3 ∨ q = 5) (hne : q ≠ p) :
    q ∣ p^4-1 ∧ ¬ q ∣ p^4 ∧ (q = 2 → padicValNat 2 (p^4+1) = 1) := by
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | decide +kernel

private theorem neighbour_dvd_eighth {x m : ℕ} (hx : 1 < x)
    (gap : m+1=x ∨ x+1=m) : m ∣ x^8-1 := by
  have hp : 1 ≤ x^8 := (one_lt_pow' hx (by decide : (8:ℕ) ≠ 0)).le
  have hf : x^8-1 = (x-1)*(x+1)*(x^2+1)*(x^4+1) := by
    rw [Nat.sub_eq_iff_eq_add hp]
    cases x with
    | zero => omega
    | succ x => simp only [Nat.add_sub_cancel]; ring
  rw [hf]
  have h : m ∣ (x-1)*(x+1) := by
    rcases gap with h | rfl
    · rw [← h, Nat.add_sub_cancel]
      exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  exact dvd_trans (dvd_trans h (dvd_mul_right _ _)) (dvd_mul_right _ _)

private theorem neighbour_bound {p a m : ℕ} (hp : p.Prime) (hp5 : p ≤ 5) (ha : 0<a)
    (gap : m+1=p^a ∨ p^a+1=m) (hs : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ 5) :
    m ∣ (p^4-1)*(2*a) := by
  have hp1 := hp.one_lt
  have hx : 1 < p^a := one_lt_pow' hp1 ha.ne'
  have hb : 1 < p^4 := one_lt_pow' hp1 (by decide)
  have hz : 0 < 2*a := by omega
  have hg : Nat.Coprime m (p^a) := by
    rcases gap with h | h
    · rw [← h]; simp
    · rw [← h]; simp
  have hd : m ∣ (p^4)^(2*a)-1 := by
    simpa only [← pow_mul, show 4*(2*a)=a*8 by omega] using neighbour_dvd_eighth hx gap
  have hdpos : 0 < (p^4)^(2*a)-1 := by
    have := one_lt_pow' hb hz.ne'
    omega
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hqm : q ∣ m := dvd_trans (dvd_pow_self _ hk0) hk
  have hne : q ≠ p := by
    intro eq
    have hpow : q ∣ p^a := by rw [eq]; exact dvd_pow_self p ha.ne'
    have h := Nat.dvd_gcd hqm hpow
    change Nat.gcd m (p^a) = 1 at hg
    rw [hg] at h
    exact hq.not_dvd_one h
  obtain ⟨hsub,hbase,htwo⟩ := mod_facts (prime_le_five hp hp5) (prime_le_five hq (hs q hq hqm)) hne
  let : Fact q.Prime := ⟨hq⟩
  have hsmall := (padicValNat_dvd_iff_le (p:=q) hdpos.ne').mp (dvd_trans hk hd)
  have hbm : 0 < p^4-1 := by omega
  apply (padicValNat_dvd_iff_le (p:=q) (Nat.mul_pos hbm hz).ne').mpr
  rw [padicValNat.mul hbm.ne' hz.ne']
  by_cases h2 : q = 2
  · subst q
    have h := padicValNat.pow_two_sub_one hb hbase hz.ne' (even_two_mul a)
    rw [htwo rfl] at h
    omega
  · have he := padicValNat.pow_sub_pow (p:=q) (hq.odd_of_ne_two h2) (x:=p^4) (y:=1) hb hsub hbase hz.ne'
    simp only [one_pow] at he
    exact hsmall.trans_eq he

private theorem growth {a : ℕ} (ha : 16 ≤ a) : 1248*a+1 < 2^a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem small_table : ∀ p : Fin 6, p.val.Prime → ∀ a : Fin 16,
    let x := p.val^a.val
    let b := (p.val^4-1)*(2*a.val)
    (16<x → x-1 ∣ b → ¬13 ∣ x-1 → x=25 ∨ x=81) ∧
    (16<x+1 → x+1 ∣ b → ¬13 ∣ x+1 → x+1=25 ∨ x+1=81) := by
  decide +kernel

private theorem classify_power_neighbour {p a m : ℕ} (hp : p.Prime) (hp5 : p ≤ 5) (ha : 0 < a)
    (gap : m+1=p^a ∨ p^a+1=m) (hs : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ 5)
    (hm : 16 < max (p^a) m) : max (p^a) m = 25 ∨ max (p^a) m = 81 := by
  have hd := neighbour_bound hp hp5 ha gap hs
  have hp1 := hp.one_lt
  have hbase : 1 < p^4 := one_lt_pow' hp1 (by decide)
  have hbaseMax : p^4-1 ≤ 624 := by
    rcases prime_le_five hp hp5 with rfl | rfl | rfl <;> decide
  have hlim : m ≤ 1248*a := by
    calc
      m ≤ (p^4-1)*(2*a) := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hd
      _ ≤ 624*(2*a) := Nat.mul_le_mul_right _ hbaseMax
      _ = 1248*a := by ring
  have hbound : p^a ≤ 1248*a + 1 := by rcases gap with h|h <;> omega
  have ha16 : a < 16 := by
    by_contra! h
    have hu : 2^a ≤ p^a := Nat.pow_le_pow_left (by omega) a
    have := growth h
    omega
  have h13 : ¬13 ∣ m := fun hh => by
    have := hs 13 (by decide) hh
    omega
  have ht := small_table ⟨p, by omega⟩ hp ⟨a,ha16⟩
  change (16 < p^a → p^a-1 ∣ (p^4-1)*(2*a) → ¬13 ∣ p^a-1 → p^a=25 ∨ p^a=81) ∧
    (16 < p^a+1 → p^a+1 ∣ (p^4-1)*(2*a) → ¬13 ∣ p^a+1 → p^a+1=25 ∨ p^a+1=81) at ht
  rcases gap with h|h
  · rw [max_eq_left (by omega : m ≤ p^a)] at hm ⊢
    have he : m=p^a-1 := by omega
    exact ht.1 hm (he ▸ hd) (he ▸ h13)
  · rw [max_eq_right (by omega : p^a ≤ m)] at hm ⊢
    simpa only [h] using ht.2 (by omega) (h.symm ▸ hd) (h.symm ▸ h13)

theorem classify_with_power {n : ℕ} (hn : 16<n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n*(n-1) → q ≤ 5)
    (hpow : IsPrimePow n ∨ IsPrimePow (n-1)) : n=25 ∨ n=81 := by
  have hpred : n-1+1=n := by omega
  rcases hpow with h | h
  · obtain ⟨p,a,hp,ha,he⟩ := (isPrimePow_nat_iff _).mp h
    have hp5 := hs p hp (dvd_mul_of_dvd_left (he ▸ dvd_pow_self p ha.ne') _)
    have hm : max (p^a) (n-1)=n := by rw [he]; omega
    have hres := classify_power_neighbour hp hp5 ha (Or.inl (hpred.trans he.symm))
      (fun q hq hqn => hs q hq (dvd_mul_of_dvd_right hqn _)) (hm.symm ▸ hn)
    simpa only [hm] using hres
  · obtain ⟨p,a,hp,ha,he⟩ := (isPrimePow_nat_iff _).mp h
    have hp5 := hs p hp (dvd_mul_of_dvd_right (he ▸ dvd_pow_self p ha.ne') _)
    have hm : max (p^a) n=n := by rw [he]; omega
    have hres := classify_power_neighbour hp hp5 ha (Or.inr (by omega : p^a+1=n))
      (fun q hq hqn => hs q hq (dvd_mul_of_dvd_left hqn _)) (hm.symm ▸ hn)
    simpa only [hm] using hres

end OMA.E373Smooth

namespace Erdos373.ShortDescending

private theorem exponent_cut {b e c n : Nat} (hb : 0<b) (lo : b^e≤n) (hi : n<b^c) :
    e<c := by
  by_cases h : e<c
  · exact h
  · have h' := Nat.pow_le_pow_right hb (show c≤e by omega)
    omega

private theorem finite_products : ∀ i : Fin 13, ∀ j : Fin 5, ∀ l : Fin 2,
    (2^i.val*6^j.val*120^l.val : Nat) ≠ 600 ∧
    (2^i.val*6^j.val*120^l.val : Nat) ≠ 6480 := by decide +kernel

theorem terminal_pair_product (x y z : Nat) :
    (2^x*6^y*120^z : Nat) ≠ 600 ∧ (2^x*6^y*120^z : Nat) ≠ 6480 := by
  let N := 2^x*6^y*120^z
  change N ≠ 600 ∧ N ≠ 6480
  by_cases cap : N≤6480
  · have posx : 0<(2:Nat)^x := Nat.pow_pos (by decide)
    have posy : 0<(6:Nat)^y := Nat.pow_pos (by decide)
    have posz : 0<(120:Nat)^z := Nat.pow_pos (by decide)
    have lowxy : (2:Nat)^x*6^y≤N := Nat.le_mul_of_pos_right _ posz
    have lx := Nat.le_trans (Nat.le_mul_of_pos_right (2^x) posy) (Nat.le_trans lowxy cap)
    have ly := Nat.le_trans (Nat.le_mul_of_pos_left (6^y) posx) (Nat.le_trans lowxy cap)
    have lz := Nat.le_trans (Nat.le_mul_of_pos_left (120^z) (Nat.mul_pos posx posy)) cap
    have cx : x<13 := exponent_cut (by decide) lx (by decide)
    have cy : y<5 := exponent_cut (by decide) ly (by decide)
    have cz : z<2 := exponent_cut (by decide) lz (by decide)
    exact finite_products ⟨x,cx⟩ ⟨y,cy⟩ ⟨z,cz⟩
  · omega


private theorem supported_prime {p x y z : Nat} (hp : p.Prime)
    (hd : p ∣ 2^x * 6^y * 120^z) : p ≤ 5 := by
  have dvd120 : p ∣ 120 := by
    rcases hp.dvd_mul.mp hd with xy | hz
    · rcases hp.dvd_mul.mp xy with hx | hy
      · exact Nat.dvd_trans (hp.dvd_of_dvd_pow hx) (by decide : (2:Nat) ∣ 120)
      · exact Nat.dvd_trans (hp.dvd_of_dvd_pow hy) (by decide : (6:Nat) ∣ 120)
    · exact hp.dvd_of_dvd_pow hz
  change p ∣ 2^3 * 3 * 5 at dvd120
  rcases hp.dvd_mul.mp dvd120 with h6 | h5
  · rcases hp.dvd_mul.mp h6 with h2 | h3
    · exact (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2)).trans (by decide)
    · exact (Nat.le_of_dvd (by decide) h3).trans (by decide)
  · exact Nat.le_of_dvd (by decide) h5

private theorem descending_prefix {n a k : Nat} (ha : a≤k) :
    n.descFactorial a ∣ n.descFactorial k := by
  rw [←Nat.descFactorial_mul_descFactorial (n:=n) ha]
  exact Nat.dvd_mul_left _ _

/-- The two-neighbor classification suffices even for lengths larger than six. -/
theorem exclude_descending_of_twins
    (htwin : ∀ n : Nat, 16<n →
      (∀ p : Nat, p.Prime → p ∣ n*(n-1) → p≤5) → n=25 ∨ n=81)
    (n k x y z : Nat) (hn : 16<n) (hk : 2≤k) :
    n.descFactorial k ≠ 2^x * 6^y * 120^z := by
  intro eq
  have smooth {p : Nat} (hp : p.Prime) (hd : p ∣ n.descFactorial k) : p≤5 :=
    supported_prime hp (eq ▸ hd)
  have hprefix : n*(n-1) = n.descFactorial 2 := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    exact Nat.mul_comm _ _
  have twin := htwin n hn (fun p hp hd =>
    smooth hp (Nat.dvd_trans (hprefix ▸ hd) (descending_prefix hk)))
  rcases twin with rfl | rfl
  · by_cases two : k=2
    · subst k
      exact (terminal_pair_product x y z).1 eq.symm
    · exact (by decide : ¬ (23:Nat)≤5) (smooth (p:=23) (by decide) (Nat.dvd_trans
        (by decide : (23:Nat) ∣ (25:Nat).descFactorial 3) (descending_prefix (by omega))))
  · by_cases two : k=2
    · subst k
      exact (terminal_pair_product x y z).2 eq.symm
    · exact (by decide : ¬ (79:Nat)≤5) (smooth (p:=79) (by decide) (Nat.dvd_trans
        (by decide : (79:Nat) ∣ (81:Nat).descFactorial 3) (descending_prefix (by omega))))

theorem registered_of_twins
    (htwin : ∀ n : Nat, 16<n →
      (∀ p : Nat, p.Prime → p ∣ n*(n-1) → p≤5) → n=25 ∨ n=81) :
    ∀ n k x y z : Nat, 16<n → 2≤k → k≤6 → n.descFactorial k ≠ 2^x*6^y*120^z :=
  fun n k x y z hn hk _ => exclude_descending_of_twins htwin n k x y z hn hk

end Erdos373.ShortDescending

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2.H1 :=
  Erdos373.ShortDescending.registered_of_twins fun _ hn hs =>
    OMA.E373Smooth.classify_with_power hn hs (OMA.E373Smooth.neighbour_power hn hs)
