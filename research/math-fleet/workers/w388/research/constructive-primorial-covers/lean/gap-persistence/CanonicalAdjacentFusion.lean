import CanonicalExtremalGap
import AdjacentFusion

namespace W388GapPersistence

/-- The first product period contains a copy in which the prescribed old
    unit is removed by the added coprime modulus. -/
private theorem choose_middle_copy {m q b : Nat} (mpos : 0 < m) (qpos : 0 < q)
    (old : b < m) (cop : m.Coprime q) :
    ∃ i, i < q ∧ q ∣ b+i*m := by
  let z := Nat.chineseRemainder cop b 0
  have bound : (z : Nat) < m*q := Nat.chineseRemainder_lt_mul cop b 0 mpos.ne' qpos.ne'
  have congr : (z : Nat)%m=b := by
    calc
      (z : Nat)%m = b%m := z.2.1
      _ = b := Nat.mod_eq_of_lt old
  have eq : b+((z : Nat)/m)*m=(z : Nat) := by
    rw [Nat.mul_comm ((z : Nat)/m) m]
    simpa only [congr] using Nat.mod_add_div (z : Nat) m
  refine ⟨(z : Nat)/m, (Nat.div_lt_iff_lt_mul mpos).2 (by simpa only [Nat.mul_comm] using bound),?_⟩
  rw [eq]
  exact Nat.modEq_zero_iff_dvd.mp z.2.2

/-- In the ordinary catalogue, the sum of two consecutive gap widths
    occurs at the next product whenever the new prime divides neither. -/
theorem adjacent_width_mem_product {m q a b c : Nat}
    (prime : q.Prime) (fresh : ¬q ∣ m)
    (left : IsGap m a b) (right : IsGap m b c)
    (keepLeft : ¬q ∣ b-a) (keepRight : ¬q ∣ c-b) :
    c-a ∈ Erdos854.gapSet (m*q) := by
  have bm := left.2.1
  obtain ⟨i,copy,hit⟩ := choose_middle_copy (by omega : 0 < m) prime.pos bm
    (prime.coprime_iff_not_dvd.mpr fresh).symm
  have g := joined_ordinary_gap left right prime.two_le copy hit keepLeft keepRight
    (fun _ h => prime.coprime_iff_not_dvd.mpr h)
  exact canonical_gap_iff.mpr ⟨_,_,g,by omega⟩

/-- Deleting the middle site joins its two open gaps. Even when an outer
    site is also removed, their combined interior is still covered. -/
theorem cover_adjacent_at_next_prime {x a b c : Nat}
    (prime : (x+1).Prime) (left : IsGap (primorial x) a b) (right : IsGap (primorial x) b c) :
    c-a-1 ≤ Erdos687.Y (x+1) := by
  have fresh : ¬x+1 ∣ primorial x := by
    intro h
    have := prime.dvd_primorial_iff.mp h
    omega
  obtain ⟨i,_,hit⟩ := choose_middle_copy (primorial_pos x) prime.pos left.2.1
    (prime.coprime_iff_not_dvd.mpr fresh).symm
  have block := joined_nonunit_run left right prime.two_le hit
  have step : primorial (x+1) = primorial x*(x+1) := by
    simp only [primorial,Finset.prod_filter,Finset.prod_range_succ,prime,if_true]
  rw [← step] at block
  have covered := (covered_iff_nonunit_run (x+1) (c-a-1)).mpr ⟨_,block⟩
  exact le_csSup (show BddAbove {n : Nat | Green46.IsCoveredByResidues (x+1) n} from
    ⟨primorial (x+1), fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩) covered

theorem maxGap_ge_adjacent_at_next_prime {x a b c : Nat}
    (large : 3 ≤ x+1) (prime : (x+1).Prime)
    (left : IsGap (primorial x) a b) (right : IsGap (primorial x) b c) :
    c-a ≤ Erdos854.maxGap (primorial (x+1)) := by
  rw [maxGap_primorial_eq_Y_succ large]
  have := cover_adjacent_at_next_prime prime left right
  omega

#print axioms adjacent_width_mem_product
#print axioms cover_adjacent_at_next_prime
#print axioms maxGap_ge_adjacent_at_next_prime

end W388GapPersistence
