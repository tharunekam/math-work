namespace OMA.A093811Tail
open Finset

/-- Specialize the canonical Hasler block loss to an arbitrary nonsmooth
cofactor of a common all-nine prefix. Its remainder serves as the offset. -/
theorem nonsmooth_prefix_loss {p h t q : ℕ} (ht : h*t ≤ p) (hq : 2 ≤ q)
    (hu : q < 10^h) (hnonsmooth : ¬q ∣ 10^p) :
    weight ((10^p-1)/q) * 9^t ≤ 8^t * 9^p := by
  let A : ℕ := 10^p
  let b := A%q
  let d := A/q
  have hqpos : 0<q := by omega
  have hA : 0<A := by dsimp [A]; positivity
  have hbl : b<q := Nat.mod_lt _ hqpos
  have hbp : 0<b := by
    by_contra! bad
    exact hnonsmooth (Nat.dvd_of_mod_eq_zero (show A%q=0 by change b=0; omega))
  have hne : ¬q ∣ b := fun div => (Nat.not_le_of_lt hbl) (Nat.le_of_dvd hbp div)
  have eqA : q*d+b=A := by
    simpa only [b,d,Nat.add_comm] using Nat.mod_add_div A q
  have hov : 10^p ∣ q*d+b := by rw [eqA]; exact dvd_refl _
  have hd : d<10^p := Nat.div_lt_self hA (by omega)
  have prev : (A-1)/q=d := by
    have eq : A-1 = (b-1)+q*d := by omega
    rw [eq,Nat.add_mul_div_left _ _ hqpos,Nat.div_eq_of_lt (by omega : b-1<q),Nat.zero_add]
  change weight ((A-1)/q)*9^t ≤ _
  rw [prev]
  exact Hasler093811.small_cofactor ht hu (hbl.trans hu) hov hne hd

/-- Sum the block loss over the actual nonsmooth divisors in an all-nine prefix.
The bound allows every possible cofactor below the given decimal cutoff. -/
theorem nonsmooth_sum_of_nines {p h t K n : ℕ} (ht : h*t ≤ p) (hpK : p ≤ K)
    (hz : n/10^(K-p) = 10^p-1) :
    (∑ q ∈ n.divisors.filter (fun q => q < 10^h ∧ ¬q ∣ 10^p), weight (n/q))*9^t ≤
      10^h*(8^t*9^K) := by
  let S := n.divisors.filter (fun q => q < 10^h ∧ ¬q ∣ 10^p)
  have each (q : ℕ) (mem : q ∈ S) : weight (n/q)*9^t ≤ 8^t*9^K := by
    obtain ⟨qd,qu,qn⟩ := mem_filter.mp mem
    have qp := Nat.pos_of_mem_divisors qd
    have q2 : 2≤q := by
      by_contra! bad
      have equal : q=1 := by omega
      exact qn (equal ▸ one_dvd _)
    have trim := prefix_weight (K-p) (n/q)
    have ix : (n/q)/10^(K-p) = (10^p-1)/q := by
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm q,←Nat.div_div_eq_div_mul,hz]
    rw [ix] at trim
    have loss := nonsmooth_prefix_loss ht q2 qu qn
    calc
      weight (n/q)*9^t ≤ (9^(K-p)*weight ((10^p-1)/q))*9^t := Nat.mul_le_mul_right _ trim
      _ = 9^(K-p)*(weight ((10^p-1)/q)*9^t) := by ring
      _ ≤ 9^(K-p)*(8^t*9^p) := Nat.mul_le_mul_left _ loss
      _ = 8^t*(9^(K-p)*9^p) := by ring
      _ = _ := by rw [←Nat.pow_add,show K-p+p=K by omega]
  have sub : S ⊆ range (10^h) := by
    intro q mem
    exact mem_range.mpr (mem_filter.mp mem).2.1
  have card : S.card ≤ 10^h := (card_le_card sub).trans_eq (card_range _)
  change (∑ q ∈ S, weight (n/q))*9^t ≤ _
  calc
    _ = ∑ q ∈ S, weight (n/q)*9^t := Finset.sum_mul _ _ _
    _ ≤ ∑ _q ∈ S, 8^t*9^K := Finset.sum_le_sum each
    _ = S.card*(8^t*9^K) := by simp [nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ card

/-- With 1,818 leading nines the entire nonsmooth part of the registered
small-cofactor sum costs at most 47/1000 of 9^K. -/
theorem nonsmooth_1818 {K n : ℕ} (hpK : 1818 ≤ K)
    (hz : n/10^(K-1818) = 10^1818-1) :
    1000*(∑ q ∈ n.divisors.filter (fun q => q < 10^9 ∧ ¬q ∣ 10^1818), weight (n/q)) ≤
      47*9^K := by
  let T := ∑ q ∈ n.divisors.filter (fun q => q < 10^9 ∧ ¬q ∣ 10^1818), weight (n/q)
  have bound : T*9^202 ≤ 10^9*(8^202*9^K) :=
    nonsmooth_sum_of_nines (h:=9) (t:=202) (by decide) hpK hz
  have numeric : (1000:ℕ)*10^9*8^202 ≤ 47*9^202 := by decide +kernel
  change 1000*T ≤ _
  apply Nat.le_of_mul_le_mul_right (c:=9^202) _ (by decide)
  calc
    _ = 1000*(T*9^202) := by ring
    _ ≤ 1000*(10^9*(8^202*9^K)) := Nat.mul_le_mul_left _ bound
    _ = (1000*10^9*8^202)*9^K := by ring
    _ ≤ (47*9^202)*9^K := Nat.mul_le_mul_right _ numeric
    _ = _ := by ring

end OMA.A093811Tail
