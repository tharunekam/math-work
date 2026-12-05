import PowerPacket

/-! Bertrand primes on disjoint dyadic intervals cover the exceptional powers of two,
giving an explicit bound with a half-width primorial and a logarithmic number of reserves. -/

namespace Fleet687.Progression

private theorem product_le_power (S : Finset ℕ) (B : ℕ) (bound : ∀ q ∈ S, q ≤ B) :
    (∏ q ∈ S, q) ≤ B^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S fresh ih =>
    rw [Finset.prod_insert fresh, Finset.card_insert_of_notMem fresh, pow_succ]
    have at_q := bound q (Finset.mem_insert_self q S)
    have rest := ih (fun j hj => bound j (Finset.mem_insert_of_mem hj))
    exact (Nat.mul_le_mul at_q rest).trans_eq (Nat.mul_comm _ _)

theorem next_prime_bound_power_packets {x z p k L : ℕ} (logBound : k ≤ 2^L)
    (old : 2^(2*(L+1))*halfRadius k ≤ z)
    (zp : z < p) (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q=p)
    (gap : Erdos687.Y z+1 < (2*p)*(k+1)) :
    Erdos687.Y x < 2*(Erdos687.Y z+1)+(2*p)*
      (4^(halfRadius k)*(2^(2*(L+1))*halfRadius k)^(2*(L+1))) := by
  classical
  let E := 2*(L+1)
  let R := halfRadius k
  let B := 2^E*R
  have R3 : 3 ≤ R := le_max_left _ _
  have Rpos : R≠0 := by omega
  have pool (i : Fin E) :
      ∃ q : ℕ, q.Prime ∧ 2^i.val*R<q ∧ q≤2^(i.val+1)*R := by
    obtain ⟨q,hq,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^i.val*R)
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) Rpos)
    refine ⟨q,hq,lo,?_⟩
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hi
  let Q (i : Fin E) := (pool i).choose
  have spec (i : Fin E) : (Q i).Prime ∧ 2^i.val*R < Q i ∧ Q i ≤ 2^(i.val+1)*R :=
    (pool i).choose_spec
  have powerMono {i j : ℕ} (h : i≤j) : 2^i*R ≤ 2^j*R :=
    Nat.mul_le_mul_right R ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr h)
  have r_le (i : ℕ) : R ≤ 2^i*R := by simpa using powerMono (i := 0) (Nat.zero_le i)
  have strict : StrictMono Q := by
    intro i j ij
    exact (spec i).2.2.trans_lt ((powerMono (show i.val+1 ≤ j.val from ij)).trans_lt (spec j).2.1)
  have fresh (i : Fin E) : halfRadius k < Q i := (r_le i.val).trans_lt (spec i).2.1
  have high (i : Fin E) : Q i ≤ B := (spec i).2.2.trans (powerMono i.isLt)
  have rB : R ≤ B := r_le E
  have bz : B ≤ z := old
  have facts (q : ℕ) (h : q ∈ powerPrimes k Q) : q ≤ z ∧ q.Prime ∧ q≠2 := by
    rcases Finset.mem_union.mp h with sm | reserve
    · obtain ⟨odd,inRange⟩ := Finset.mem_erase.mp sm
      obtain ⟨lo,pr⟩ := Nat.mem_primesLE.mp inRange
      exact ⟨lo.trans (rB.trans bz),pr,odd⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp reserve
      have large : R < Q i := fresh i
      exact ⟨(high i).trans bz,(spec i).1,by omega⟩
  have cop : (∏ q ∈ powerPrimes k Q, q).Coprime (2*p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    obtain ⟨small,pr,odd⟩ := facts q hq
    exact ((Nat.coprime_primes pr Nat.prime_two).mpr odd).mul_right
      ((Nat.coprime_primes pr prime).mpr (by omega))
  have raw := next_prime_bound_of_packet (show 2≤z by omega) zp prime only
    (fun q hq => (facts q hq).1) (fun q hq => (facts q hq).2.1) cop
    (powerResidue k Q) (power_packet logBound strict.injective fresh) gap
  have disjoint : Disjoint (halfSmall k) (Finset.univ.image Q) := Finset.disjoint_left.mpr (by
    intro q hsmall hreserve
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hreserve
    exact (not_le_of_gt (fresh i)) (Nat.le_of_mem_primesLE (Finset.mem_erase.mp hsmall).2))
  have oldProduct : (∏ q ∈ halfSmall k, q) ≤ 4^R := by
    apply le_trans ?_ (primorial_le_four_pow R)
    rw [primorial_eq_prod_primesLE]
    apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.erase_subset 2 _)
    intro q hq _
    exact (Nat.prime_of_mem_primesLE hq).one_le
  have poolCard : (Finset.univ.image Q).card ≤ E := by
    calc
      _ ≤ (Finset.univ : Finset (Fin E)).card := Finset.card_image_le
      _ = E := by simp
  have newProduct : (∏ q ∈ Finset.univ.image Q, q) ≤ B^E := by
    apply le_trans (product_le_power _ B ?_)
      ((Nat.pow_le_pow_iff_right (by omega : 1<B)).mpr poolCard)
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact high i
  have product : (∏ q ∈ powerPrimes k Q, q) ≤ 4^R*B^E := by
    rw [powerPrimes, Finset.prod_union disjoint]
    exact Nat.mul_le_mul oldProduct newProduct
  have diameter : (∏ q ∈ powerPrimes k Q, q)-k-1 ≤ 4^R*B^E := by omega
  exact raw.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left (2*p) diameter) _)

#print axioms next_prime_bound_power_packets

end Fleet687.Progression
