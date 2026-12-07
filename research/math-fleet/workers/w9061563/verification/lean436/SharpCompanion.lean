import Mathlib

/-!
# Prime witnesses for the upper-half deletion argument

A deletion removes a multiple of `q` from one residue class modulo `L`.
The remaining points all occupy a single nonzero residue class modulo `q`.
-/

namespace OMA.Erdos13Upper.Sharp

open scoped BigOperators

/-- A newly acquired prime power contributes at least its base to the
integer factor by which the running least common multiple grows. -/
theorem prime_mul_dvd_lcm {p e L q : ℕ} (hp : p.Prime)
    (hd : p ^ e ∣ q) (hnew : ¬p ^ e ∣ L) :
    p * L ∣ Nat.lcm L q := by
  obtain ⟨k, hk⟩ := Nat.dvd_lcm_left L q
  have hpow : p ^ e ∣ L * k := by
    rw [← hk]
    exact hd.trans (Nat.dvd_lcm_right L q)
  have hpk : p ∣ k := by
    by_contra h
    have hc : Nat.Coprime (p ^ e) k := (hp.coprime_pow_of_not_dvd h).symm
    exact hnew (hc.dvd_of_dvd_mul_right hpow)
  obtain ⟨d, hd'⟩ := hpk
  refine ⟨d, ?_⟩
  rw [hk, hd']
  ac_rfl

/-- A nonzero residue of the survivors selects a prime power present in the
deleted modulus and missing from both the survivor and the previous lcm. -/
theorem deletion_prime {a b q L : ℕ} (hqa : q ∣ a)
    (previous : Nat.ModEq L a b) (hqb : ¬q ∣ b) :
    ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ q ∧ (¬p ^ e ∣ b) ∧
      (¬p ^ e ∣ L) ∧ p * L ∣ Nat.lcm L q := by
  classical
  have exists_power : ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ q ∧ ¬p ^ e ∣ b := by
    by_contra h
    apply hqb
    apply (Nat.dvd_iff_prime_pow_dvd_dvd b q).2
    intro p e hp hd
    by_contra hnb
    exact h ⟨p, e, hp, hd, hnb⟩
  obtain ⟨p, e, hp, hd, hnb⟩ := exists_power
  have hnew : ¬p ^ e ∣ L := by
    intro hL
    have hab : Nat.ModEq (p ^ e) a b := Nat.ModEq.of_dvd hL previous
    exact hnb (Nat.modEq_zero_iff_dvd.mp
      (hab.symm.trans (Nat.modEq_zero_iff_dvd.mpr (hd.trans hqa))))
  exact ⟨p, e, hp, hd, hnb, hnew, prime_mul_dvd_lcm hp hd hnew⟩

/-- The chosen prime power misses every surviving point in the common residue. -/
theorem deletion_prime_for_tail {a q L : ℕ} (T : Finset ℕ) (hne : T.Nonempty)
    (hqa : q ∣ a) (previous : ∀ x ∈ T, Nat.ModEq L a x)
    (single : ∀ x ∈ T, ∀ y ∈ T, Nat.ModEq q x y) (avoids : ∀ x ∈ T, ¬q ∣ x) :
    ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ q ∧ (¬p ^ e ∣ L) ∧
      (∀ x ∈ T, ¬p ^ e ∣ x) ∧ p * L ∣ Nat.lcm L q := by
  obtain ⟨b, hb⟩ := hne
  obtain ⟨p, e, hp, hd, hnb, hnew, gain⟩ :=
    deletion_prime hqa (previous b hb) (avoids b hb)
  refine ⟨p, e, hp, hd, hnew, ?_, gain⟩
  intro x hx hpx
  have hbx : Nat.ModEq (p ^ e) b x := Nat.ModEq.of_dvd hd (single b hb x hx)
  exact hnb (Nat.modEq_zero_iff_dvd.mp (hbx.trans (Nat.modEq_zero_iff_dvd.mpr hpx)))

/-- At any later deletion, the old prime power divides the running lcm and
misses the new pivot. A new prime-power witness must use a different prime. -/
theorem distinct_deletion_primes {p p' e f L a q : ℕ}
    (in_previous : p ^ e ∣ L) (misses_pivot : ¬p ^ e ∣ a)
    (divides_modulus : p' ^ f ∣ q) (modulus_dvd_pivot : q ∣ a)
    (new_power : ¬p' ^ f ∣ L) : p ≠ p' := by
  rintro rfl
  rcases le_total f e with h | h
  · exact new_power ((pow_dvd_pow _ h).trans in_previous)
  · exact misses_pivot ((pow_dvd_pow _ h).trans (divides_modulus.trans modulus_dvd_pivot))

/-- Multiplying the gains along a deletion sequence gives a divisor of the
terminal lcm; the initial lcm can be arbitrary. -/
theorem product_dvd_final (p L : ℕ → ℕ) (n : ℕ)
    (gain : ∀ i < n, p i * L i ∣ L (i+1)) :
    (∏ i ∈ Finset.range n, p i) * L 0 ∣ L n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih (fun i hi => gain i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    refine Dvd.dvd.trans ?_ (gain n (Nat.lt_succ_self n))
    refine ⟨d, ?_⟩
    rw [Finset.prod_range_succ, hd]
    ac_rfl

end OMA.Erdos13Upper.Sharp

/-! Weighted residue-class rounding for the unrestricted arity companion to Erdős 13. -/

namespace Erdos13SharpWeights

/-- Two interval counts with the same residue bound can be combined before rounding.
Here `u` is the number of points above the minimum, and `v` counts those tail
points at most `r*m`. The interval lengths `b` and `d` exclude the minimum. -/
theorem weighted_tail_core {r m a q c u v b d : ℕ}
    (qpos : 0 < q) (half : (r+1)*m ≤ 2*a)
    (big_length : b+a = (r+1)*m) (low_length : d+a = r*m)
    (density : (r+2)*c ≤ 2*q)
    (large_count : q*u ≤ c*(b+q)) (low_count : q*v ≤ c*(d+q)) :
    r*u+v ≤ r*m+(r+1)*c := by
  have lengths : 2*(r*b+d) ≤ (r+2)*(r*m) := by
    have hhalf := Nat.mul_le_mul_left (r+1) half
    have hbig := congrArg (fun z : ℕ => r*z) big_length
    change r*(b+a) = r*((r+1)*m) at hbig
    nlinarith only [hhalf, hbig, low_length, Nat.zero_le m]
  have product_bound : c*(r*b+d) ≤ q*(r*m) := by
    have h₁ := Nat.mul_le_mul_left c lengths
    have h₂ := Nat.mul_le_mul_right (r*m) density
    nlinarith only [h₁, h₂]
  have total : q*(r*u+v) ≤ c*(r*b+d)+q*((r+1)*c) := by
    have h := Nat.mul_le_mul_left r large_count
    nlinarith only [h, low_count]
  have scaled : q*(r*u+v) ≤ q*(r*m+(r+1)*c) := calc
    _ ≤ c*(r*b+d)+q*((r+1)*c) := total
    _ ≤ q*(r*m)+q*((r+1)*c) := Nat.add_le_add_right product_bound _
    _ = _ := (Nat.mul_add _ _ _).symm
  apply Nat.le_of_not_gt
  intro contrary
  exact (Nat.not_lt_of_ge scaled) (Nat.mul_lt_mul_of_pos_left contrary qpos)

/-- Weighted upper-half estimate with the minimum restored. The upper
tail and its nontop subinterval can both be bounded using the same `c` residues. -/
theorem weighted_suffix_bound {r m a q c s top : ℕ}
    (qpos : 0 < q) (half : (r+1)*m < 2*a) (minimum_le : a ≤ r*m)
    (top_lt : top < s) (density : (r+2)*c ≤ 2*q)
    (tail_count : q*(s-1) ≤ c*((r+1)*m-a+q))
    (low_count : q*(s-top-1) ≤ c*(r*m-a+q)) :
    (r+1)*s ≤ r*m+top+(r+1)*(c+1) := by
  have a_le : a ≤ (r+1)*m := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have bound := weighted_tail_core qpos (Nat.le_of_lt half)
    (Nat.sub_add_cancel a_le) (Nat.sub_add_cancel minimum_le) density tail_count low_count
  have all_count : s-1+1 = s := by omega
  have nontop : (s-top-1)+1+top = s := by omega
  have restore := congrArg (fun z : ℕ => r*z) all_count
  change r*((s-1)+1) = r*s at restore
  nlinarith only [bound, nontop, restore]

/-- The residue bound from Kneser implies the required density throughout
the intermediate range, including its left endpoint `q = r+2`. -/
theorem middle_density {r q c : ℕ} (hr : 2 ≤ r) (lower : r+2 ≤ q)
    (kneser : r*c ≤ q+r-2) : (r+2)*c ≤ 2*q := by
  by_cases small : c ≤ 1
  · have bound := Nat.mul_le_mul_left (r+2) small
    rw [Nat.mul_one] at bound
    omega
  · obtain ⟨u, rfl⟩ : ∃ u : ℕ, r=u+2 := ⟨r-2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v : ℕ, c=v+2 := ⟨c-2, by omega⟩
    have k : (u+2)*(v+2)+2 ≤ q+(u+2) := by omega
    nlinarith only [k, Nat.zero_le (u*v)]

/-- For `r+2 ≤ q < 100*r` the rounding cost is at most `101*(r+1)`. -/
theorem middle_weight_bound {r m a q c s top : ℕ} (hr : 3 ≤ r)
    (lower : r+2 ≤ q) (upper : q < 100*r) (kneser : r*c ≤ q+r-2)
    (half : (r+1)*m < 2*a) (minimum_le : a ≤ r*m) (top_lt : top < s)
    (tail_count : q*(s-1) ≤ c*((r+1)*m-a+q))
    (low_count : q*(s-top-1) ≤ c*(r*m-a+q)) :
    (r+1)*s ≤ r*m+top+101*(r+1) := by
  have max_classes : c ≤ 100 := by
    apply Nat.le_of_not_gt
    intro large
    have h := Nat.mul_le_mul_left r (show 101 ≤ c by omega)
    rw [Nat.mul_comm r 101] at h
    omega
  have bound := weighted_suffix_bound (by omega : 0 < q) half minimum_le top_lt
    (middle_density (by omega) lower kneser) tail_count low_count
  have rounded := Nat.mul_le_mul_left (r+1) (show c+1 ≤ 101 by omega)
  rw [Nat.mul_comm (r+1) 101] at rounded
  omega

end Erdos13SharpWeights

namespace Erdos13UpperSharp

open Finset

/-- A distinct prime at every point blocks all repeated sums of larger points. -/
theorem admissible_of_residue_profiles {r : ℕ} {A : Finset ℕ}
    (profiles : ∀ a ∈ A, ∃ p : ℕ, p ∣ a ∧ ¬ p ∣ r ∧
      ∀ x ∈ A, a < x → (x : ZMod p) = 1) :
    ∀ a ∈ A, ∀ b : Fin r → ℕ, (∀ i, b i ∈ A) →
      (∀ i, a < b i) → ¬ a ∣ ∑ i, b i := by
  intro a ha b hmem hgt divides
  obtain ⟨p, hp, hpr, hone⟩ := profiles a ha
  have hz := (ZMod.natCast_eq_zero_iff (∑ i, b i) p).2 (dvd_trans hp divides)
  have he : ((∑ i, b i : ℕ) : ZMod p) = (r : ZMod p) := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ _ : Fin r, (1 : ZMod p) :=
        Finset.sum_congr rfl (fun i _ => hone (b i) (hmem i) (hgt i))
      _ = _ := by simp
  exact hpr ((ZMod.natCast_eq_zero_iff r p).1 (he.symm.trans hz))

def exampleSet : Finset ℕ := {440, 441, 445, 469, 649}

private theorem block_sum {p a : ℕ} (hp : p ∣ a) (b : Fin 649 → ℕ)
    (hc : ∀ i, (b i : ZMod p) = 649) (hn : (649 * 649 : ZMod p) ≠ 0) :
    ¬ a ∣ ∑ i, b i := by
  intro divides
  have hz : ((∑ i, b i : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans hp divides)
  have he : ((∑ i, b i : ℕ) : ZMod p) = 649 * 649 := by
    rw [Nat.cast_sum]
    calc
      _ = ∑ _ : Fin 649, (649 : ZMod p) := Finset.sum_congr rfl (fun i _ => hc i)
      _ = _ := by simp [nsmul_eq_mul]
  exact hn (he.symm.trans hz)

theorem example_admissible :
    ∀ a ∈ exampleSet, ∀ b : Fin 649 → ℕ, (∀ i, b i ∈ exampleSet) →
      (∀ i, a < b i) → ¬ a ∣ ∑ i, b i := by
  intro a ha b hmem hgt
  have step (p : ℕ) (hp : p ∣ a)
      (matchRes : ∀ x ∈ exampleSet, a < x → (x : ZMod p) = 649)
      (hn : (649 * 649 : ZMod p) ≠ 0) : ¬ a ∣ ∑ i, b i :=
    block_sum hp b (fun i => matchRes (b i) (hmem i) (hgt i)) hn
  simp only [exampleSet, mem_insert, mem_singleton] at ha
  rcases ha with ha | ha | ha | ha | ha <;> subst a
  all_goals first
    | apply step 2 (by decide) ?_ (by decide)
    | apply step 3 (by decide) ?_ (by decide)
    | apply step 5 (by decide) ?_ (by decide)
    | apply step 7 (by decide) ?_ (by decide)
    | intro _; have last := hgt 0; have member := hmem 0;
      simp only [exampleSet, mem_insert, mem_singleton] at member; omega
  all_goals
    intro x hx above
    simp only [exampleSet, mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx | hx | hx <;> subst x <;> first | omega | decide

theorem error_at_649 (C : ℕ)
    (bound : ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 (650*m) →
      (∀ a ∈ A, ∀ b : Fin 649 → ℕ, (∀ i, b i ∈ A) →
        (∀ i, a < b i) → ¬ a ∣ ∑ i, b i) →
      650*(A.filter (fun x => 650*m < 2*x)).card ≤
        649*m + (Ioc (649*m) (650*m) ∩ A).card + C) : 2601 ≤ C := by
  have sub : exampleSet ⊆ Icc 1 (650*1) := by
    intro a ha
    simp only [exampleSet, mem_insert, mem_singleton] at ha
    rcases ha with h | h | h | h | h <;> subst a <;> exact mem_Icc.mpr ⟨by decide, by decide⟩
  have h := bound 1 exampleSet sub example_admissible
  have upper : (exampleSet.filter (fun x => 650*1 < 2*x)).card = 5 := by decide
  have top : (Ioc (649*1) (650*1) ∩ exampleSet).card = 0 := by decide
  rw [upper, top] at h
  omega

end Erdos13UpperSharp

#print axioms Erdos13UpperSharp.error_at_649
#print axioms Erdos13UpperSharp.admissible_of_residue_profiles
#print axioms OMA.Erdos13Upper.Sharp.product_dvd_final
#print axioms Erdos13SharpWeights.middle_weight_bound
