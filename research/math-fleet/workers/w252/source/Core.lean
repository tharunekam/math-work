import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Ring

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
