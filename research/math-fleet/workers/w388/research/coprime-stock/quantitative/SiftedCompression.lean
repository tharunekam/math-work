import SharpSigned
import SignedTilingCore

/-! Compress an arbitrary signed finite-prime cover into an initial prime
segment. Completing every small-prime row before erasing the other rows makes
the quotient of each erased row a genuinely sifted interval. -/
namespace W388SiftedCompression
open Transfert687 SurvieTotale687 Progressions687 CribleTransfert687
open OAI.Erdos970.NumberTheoryLean
open scoped BigOperators

theorem repair_rows (S R : Finset ℕ) (room : S.card≤R.card) :
    ∃ f : ℕ → ℕ, ∀ i ∈ S, ∃ p ∈ R, f p=i := by
  classical
  induction S using Finset.induction_on generalizing R with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert i S fresh ih =>
    rw [Finset.card_insert_of_notMem fresh] at room
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<R.card by omega)
    have remaining : S.card ≤ (R.erase p).card := by
      rw [Finset.card_erase_of_mem hp]
      omega
    obtain ⟨f,rows⟩ := ih (R.erase p) remaining
    refine ⟨fun q => if q=p then i else f q,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact ⟨p,hp,by simp⟩
    · obtain ⟨q,hq,hit⟩ := rows j old
      obtain ⟨neq,mem⟩ := Finset.mem_erase.mp hq
      exact ⟨q,mem,by simpa only [if_neg neq] using hit⟩

theorem quotient_charge {u H q : ℕ} (upos : 0<u) (prime : q.Prime) (above : u<q)
    (large : 256 ≤ H/u+1) (screen : H/u+1≤u) (a : ℕ → ℕ) :
    (charge (survivors u H a) a q:ℝ) ≤ 17*((H/u+1:ℕ):ℝ)/Real.log (H/u+1:ℕ) := by
  classical
  let J := H/u+1
  obtain ⟨b,embedded⟩ := charge_le_index_sieve (N:=H) prime above a
  have inclusion : siftedIndices u (H/q+1) b ⊆ siftedIndices u J b := by
    intro i hi
    obtain ⟨hr,avoid⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hr).trans_le (Nat.add_le_add_right
        (Nat.div_le_div_left above.le upos) 1)),avoid⟩
  have count := embedded.trans (Finset.card_le_card inclusion)
  rw [index_eq_cutoff] at count
  have upper := SquarefreeHarmonic.cutoffSurvivors_le_seventeen_of_le_cutoff J u b large screen
  exact (show (charge (survivors u H a) a q:ℝ) ≤
    (LargePrimeDeletion.cutoffSurvivors J u b).card by exact_mod_cast count).trans
      (by simpa only [mul_div_assoc] using upper)

theorem compress_to_Y {u z H : ℕ} (upos : 0<u) (lead : u≤z)
    (long : 256≤H/u+1) (short : H/u+1≤u) (P : Finset ℕ) (a : ℕ → ℕ)
    (primes : ∀ p ∈ P,p.Prime)
    (cover : ∀ i ∈ Finset.Icc 1 H,∃ p ∈ P,i%p=a p%p)
    (room : (((P \ u.primesLE).card:ℕ):ℝ)*(17*((H/u+1:ℕ):ℝ)/Real.log (H/u+1:ℕ)) ≤
      ((z.primesLE \ u.primesLE).card:ℝ)) :
    H ≤ Erdos687.Y z := by
  classical
  let S := survivors u H a
  let E := P \ u.primesLE
  let R := z.primesLE \ u.primesLE
  have beyond : ∀ q ∈ E, u<q ∧ q.Prime := by
    intro q hq
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hq
    exact ⟨lt_of_not_ge (fun h => out (Nat.mem_primesLE.mpr ⟨h,primes q mem⟩)),primes q mem⟩
  have empty : remaining S E a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨old,extra⟩ := Finset.mem_filter.mp hi
    obtain ⟨interval,avoid⟩ := Finset.mem_filter.mp old
    obtain ⟨q,mem,hit⟩ := cover i interval
    by_cases small : q∈u.primesLE
    · exact avoid q small hit
    · exact extra q (Finset.mem_sdiff.mpr ⟨mem,small⟩) hit
  have natLoss := finite_loss S E a
  rw [empty,Finset.card_empty,zero_add] at natLoss
  have actual : (S.card:ℝ) ≤ (R.card:ℝ) := calc
    _ ≤ ∑ q ∈ E,(charge S a q:ℝ) := by exact_mod_cast natLoss
    _ ≤ ∑ _q ∈ E, 17*((H/u+1:ℕ):ℝ)/Real.log (H/u+1:ℕ) := by
      apply Finset.sum_le_sum
      intro q hq
      exact quotient_charge upos (beyond q hq).2 (beyond q hq).1 long short a
    _ = (E.card:ℝ)*(17*((H/u+1:ℕ):ℝ)/Real.log (H/u+1:ℕ)) := by simp
    _ ≤ _ := room
  obtain ⟨f,patch⟩ := repair_rows S R (by exact_mod_cast actual)
  apply le_Y_of_covered
  refine ⟨fun p => if p∈u.primesLE then a p else f p,?_⟩
  intro i hi
  by_cases survives : i∈S
  · obtain ⟨p,hp,hit⟩ := patch i survives
    obtain ⟨pz,out⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp pz
    exact ⟨p,le,prime,by simp only [if_neg out,hit]⟩
  · have old : ∃ p∈u.primesLE,i%p=a p%p := by
      by_contra! no
      exact survives (Finset.mem_filter.mpr ⟨hi,no⟩)
    obtain ⟨p,hp,hit⟩ := old
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    exact ⟨p,le.trans lead,prime,by simpa only [if_pos hp] using hit⟩

theorem compare_heights {k u z H : ℕ} (upos : 0<u) (lead : u≤z)
    (long : 256≤H/u+1) (short : H/u+1≤u)
    (room : (k:ℝ)*(17*((H/u+1:ℕ):ℝ)/Real.log (H/u+1:ℕ)) ≤
      ((z.primesLE \ u.primesLE).card:ℝ)) (occurs : H < Erdos970.jacobsthalFunction k) :
    H ≤ Erdos687.Y z := by
  classical
  by_contra! no
  have canonical : Erdos970.IsJacobsthalBound k H := by
    apply JacobsthalExtension687.interval_bound
    intro P primes size a
    by_contra! covered
    have tail : (P \ u.primesLE).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans size
    have nonneg : 0 ≤ 17*((H/u+1:ℕ):ℝ)/Real.log (H/u+1:ℕ) := by
      apply div_nonneg (by positivity)
      apply Real.log_nonneg
      exact_mod_cast (show 1≤H/u+1 by omega)
    have allowed : ((P \ u.primesLE).card:ℝ)*(17*((H/u+1:ℕ):ℝ)/Real.log (H/u+1:ℕ)) ≤
          ((z.primesLE \ u.primesLE).card:ℝ) :=
      (mul_le_mul_of_nonneg_right (show ((P \ u.primesLE).card:ℝ)≤k by exact_mod_cast tail) nonneg).trans room
    exact (not_le_of_gt no) (compress_to_Y upos lead long short P a primes covered allowed)
  exact (Nat.not_le_of_gt occurs) (Nat.sInf_le canonical)

def exampleRow (J p : ℕ) := if p≤J then J*(p-1) else 0

theorem prime_band_exact {J u i : ℕ} (screen : J≤u) (lo : 0<i) (hi : i≤J) :
    (∀ p∈u.primesLE, i%p ≠ exampleRow J p%p) ↔ (J+i).Prime := by
  have small_row (p : ℕ) (pos : 0<p) (small : p≤J) :
      i%p=exampleRow J p%p ↔ p∣J+i := by
    unfold exampleRow
    rw [if_pos small]
    have translate := (W388SignedTiling.row_shift pos J i 0).symm.trans Nat.modEq_zero_iff_dvd
    simpa only [Nat.zero_add,Nat.ModEq] using translate
  constructor
  · intro avoids
    by_contra composite
    let p := (J+i).minFac
    have prime : p.Prime := Nat.minFac_prime (by omega)
    have square : p^2≤J+i := Nat.minFac_sq_le_self (by omega) composite
    have twice : 2*p≤p^2 := by simpa only [pow_two] using Nat.mul_le_mul_right p prime.two_le
    have small : p≤J := by omega
    exact avoids p (Nat.mem_primesLE.mpr ⟨small.trans screen,prime⟩)
      ((small_row p prime.pos small).mpr (Nat.minFac_dvd _))
  · intro prime p hp hit
    have pp := (Nat.mem_primesLE.mp hp).2
    by_cases small : p≤J
    · have equal := (Nat.prime_dvd_prime_iff_eq pp prime).mp ((small_row p pp.pos small).mp hit)
      omega
    · have ilt : i<p := by omega
      simp only [exampleRow,if_neg small,Nat.zero_mod,Nat.mod_eq_of_lt ilt] at hit
      omega

#print axioms prime_band_exact
#print axioms compare_heights
#print axioms repair_rows
#print axioms quotient_charge
#print axioms compress_to_Y
end W388SiftedCompression
