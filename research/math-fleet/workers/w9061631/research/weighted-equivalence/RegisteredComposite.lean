import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2
import WeightedFromEgyptian

/-! The bounded weighted-divisor condition is equivalent to the Egyptian
decomposition at primes other than 5. All composite denominators in the registered
10^17 window therefore follow from a 1,136-index finite calculation. -/
namespace SierpinskiEgyptianWeighted
open SierpinskiEgyptianFractionConjecture

theorem weighted_of_decomposition {p : ℕ} (hp : p.Prime) (notFive : p≠5)
    (h : HasSierpinskiDecomposition p) : Weighted p := by
  by_cases large : 5<p
  · obtain ⟨a,b,c,ha,hb,hc,rat⟩ := h
    have hyp : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have za : (a : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
    have zb : (b : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
    have zc : (c : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hc
    have crossQ : 5*(a:ℚ)*b*c = (p:ℚ)*((b:ℚ)*c+(a:ℚ)*c+(a:ℚ)*b) := by
      field_simp [hyp,za,zb,zc] at rat
      nlinarith only [rat]
    have cross : 5*a*b*c=p*(b*c+a*c+a*b) := by exact_mod_cast crossQ
    by_cases ab : a≤b
    · by_cases ac : a≤c
      · exact from_sorted_identity hp large ha hb hc ab ac cross
      · exact from_sorted_identity hp large hc ha hb (by omega) (by omega) (by
          nlinarith only [cross])
    · by_cases bc : b≤c
      · exact from_sorted_identity hp large hb ha hc (by omega) bc (by
          nlinarith only [cross])
      · exact from_sorted_identity hp large hc ha hb (by omega) (by omega) (by
          nlinarith only [cross])
  · have n4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
    have small : p=2 ∨ p=3 := by have := hp.two_le; omega
    rcases small with rfl|rfl
    · exact ⟨1,by decide,by decide,1,1,by decide,by decide,Or.inr (by decide)⟩
    · exact ⟨1,by decide,by decide,1,1,by decide,by decide,Or.inl (by decide)⟩

theorem decomposition_iff_weighted {p : ℕ} (hp : p.Prime) (notFive : p≠5) :
    HasSierpinskiDecomposition p ↔ Weighted p := by
  refine ⟨weighted_of_decomposition hp notFive,?_⟩
  intro w
  obtain ⟨x,r,u,v,hx,hr,form,prod,du,dv⟩ := NestedFiveTrial.from_first_denominator hp w
  exact FiveTrial.from_factor_pair hp.pos x r u v hx hr form prod du dv

private def originalMasks : List (ℕ × ℕ) := [(11,1594),(19,7558),(23,4178),(29,6588774),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem small_mask_scan :
    (List.range 1136).all (fun k => decide (k=0) ||
      !(originalMasks.all (fun v => v.2.testBit ((278460*k+1)%v.1))))=true := by
  decide +kernel

theorem small_prime_decomposition {p : ℕ} (hp : p.Prime) (upper : p≤316227766) :
    HasSierpinskiDecomposition p := by
  by_cases base : p%278460=1
  · by_contra missing
    have masks : originalMasks.all (fun v => v.2.testBit (p%v.1))=true :=
      NestedFiveTrial.surviving_masks hp base missing
    let k := p/278460
    have form : 278460*k+1=p := by
      have eqn := Nat.mod_add_div p 278460
      simpa only [k,base,Nat.add_comm 1] using eqn
    have bound : k<1136 := by dsimp [k]; omega
    have entry := List.all_eq_true.mp small_mask_scan k (List.mem_range.mpr bound)
    have zero : k=0 := by simpa [form,masks] using entry
    exact hp.ne_one (by simpa only [zero,Nat.mul_zero,Nat.zero_add] using form.symm)
  · exact FiveTrial.prime_outside_stewart hp base

theorem composite_through_seventeen {n : ℕ} (low : 2≤n) (high : n≤10^17)
    (composite : ¬n.Prime) (notFive : ¬5∣n) : Weighted n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have divides : p∣n := Nat.minFac_dvd n
  have upper : p≤316227766 := by
    by_contra! large
    have high' : n≤100000000000000000 := high
    have lower : 316227767≤p := by omega
    have sq : p^2≤n := Nat.minFac_sq_le_self (by omega) composite
    nlinarith only [Nat.mul_le_mul lower lower,sq,high']
  have p5 : p≠5 := by intro eqn; exact notFive (eqn ▸ divides)
  obtain ⟨c,form⟩ := divides
  have positive : 0<c := by by_contra! z; have cz : c=0 := by omega; simp [cz] at form; omega
  have w := scale positive (weighted_of_decomposition hp p5 (small_prime_decomposition hp upper))
  simpa only [form,Nat.mul_comm c p] using w

theorem registered_composite {n : ℕ} (low : 10^15<n) (high : n≤10^17)
    (base : n%278460=1) (composite : ¬n.Prime) : Weighted n := by
  have n1 : n%5=1 := calc
    n%5=(n%278460)%5 := (Nat.mod_mod_of_dvd n (by decide : 5∣278460)).symm
    _=1 := by rw [base]
  apply composite_through_seventeen (by omega) high composite
  intro d
  have := Nat.mod_eq_zero_of_dvd d
  omega

end SierpinskiEgyptianWeighted
