import RangeMasks
import MaskSupport
import TwoExtraBits
import RunLeading

namespace AdjacentMoments.RunMasks
open LeadingMoment

def weights (S : List Nat) := S.map (fun j => 2^j)

theorem weights_prod (S : List Nat) : (weights S).prod=2^S.sum := by
  induction S with
  | nil => rfl
  | cons x xs ih => simpa [weights,List.sum_cons,Nat.pow_add] using congrArg (fun a => 2^x*a) ih

theorem div_weights (S : List Nat) (R : Nat) (hr : ∀ i∈S,R≤i) :
    ∀ x∈weights S,2^R ∣ x := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact Nat.pow_dvd_pow 2 (hr i hi)

theorem pair_weights (S : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
    (hr : ∀ i∈S,R≤i) : (weights S).Pairwise (fun _ y => 2*2^R ∣ y) := by
  apply List.pairwise_map.mpr
  induction S with
  | nil => exact .nil
  | cons e tail ih =>
    obtain ⟨first,more⟩ := List.pairwise_cons.mp hs
    apply List.pairwise_cons.mpr
    constructor
    · intro j hj
      have := first j hj
      have := hr e (by simp)
      have hp := Nat.pow_dvd_pow 2 (show R+1≤j by omega)
      simpa only [Nat.pow_succ,Nat.mul_comm] using hp
    · exact ih more (fun j hj => hr j (by simp [hj]))

theorem precision (d R : Nat) (S : List Nat) (he : ∃ b,d+1=2*b)
    (hs : S.Pairwise (· < ·)) (hr : ∀ i∈S,R≤i) :
    ∃ a, moment d (weights S) = 1+d*mask S+2^(2*R+2)*a := by
  have e : 4*2^R*2^R=2^(2*R+2) := by
    rw [show 2*R+2=2+R+R by omega,Nat.pow_add,Nat.pow_add]
  exact e ▸ TwoExtraBits.quadratic_remainder d (2^R) (weights S) he (div_weights S R hr)
    (pair_weights S R hs hr)

theorem ordinary_in_range (S T : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
    (hr : ∀ i∈T,R≤i) (equal : moment 1 (weights S) = moment 3 (weights T)) :
    ∀ i∈S,R≤i := by
  cases S with
  | nil => simp
  | cons e tail =>
    obtain ⟨up, _⟩ := List.pairwise_cons.mp hs
    have low : R≤e := by
      apply Nat.le_of_not_gt
      intro he
      have hr' : ∀ i∈T,e+1≤i := fun i hi => Nat.le_trans he (hr i hi)
      obtain ⟨a,ha⟩ := TwoExtraBits.first_order 3 (2^(e+1)) (weights T) (div_weights T (e+1) hr')
      obtain ⟨b,hb⟩ := TwoExtraBits.first_order 1 (2^(e+1)) (weights tail) (div_weights tail (e+1) up)
      obtain ⟨c,hc⟩ := TwoExtraBits.first_order 2 1 (weights tail) (by simp)
      change moment 1 (weights tail) + 1*2^e*moment 2 (weights tail) = _ at equal
      rw [hb,hc,ha,Nat.pow_succ] at equal
      have scale : 2^e * (2*b+1+2*c) = 2^e * (6*a) := by grind
      have h := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e) scale
      omega
    intro i hi
    rcases List.mem_cons.mp hi with rfl | ht
    · exact low
    · have := up i ht
      omega

/-- Arbitrarily many arbitrarily long runs, with two or more absent indices between runs.
The ordinary support is unrestricted in both length and largest exponent. -/
theorem separated_no_collision (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
    (sep : Separated rs) (hs : S.Pairwise (· < ·)) (hr2 : 2≤R)
    (hr : ∀ j∈source rs,R≤j ∧ j<2*R) (hm : 5≤(source rs).length) :
    moment 1 (weights S) ≠ moment 3 (weights (source rs)) := by
  intro equal
  have ht := source_sorted sep
  have hT := fun i hi => (hr i hi).1
  have hS := ordinary_in_range S (source rs) R hs hT equal
  obtain ⟨a,ha⟩ := precision 1 R S ⟨1,rfl⟩ hs hS
  obtain ⟨b,hb⟩ := precision 3 R (source rs) ⟨2,rfl⟩ ht hT
  have sumEq : mask S+2^(2*R+2)*a=3*mask (source rs)+2^(2*R+2)*b := by omega
  have reduced := congrArg (fun n => n % 2^(2*R+2)) sumEq
  simp only [Nat.add_mul_mod_self_left] at reduced
  obtain ⟨hmasks,hlen,hexp⟩ := all_runs rs
  rw [←hmasks] at reduced
  have subset := prefix_subset (expanded rs) S (expanded_sorted sep) hs (2*R+2) reduced.symm
    (expanded_within (fun j hj => (hr j hj).2))
  have sublist := sorted_sublist_of_subset (expanded rs) S (expanded_sorted sep) hs subset
  have card := Nat.le_trans hlen sublist.length_le
  have sum := Nat.le_trans hexp (sublist_sum sublist)
  have product : 2^(weights (source rs)).length*(weights (source rs)).prod ≤ (weights S).prod := by
    rw [weights_prod,weights_prod,←Nat.pow_add]
    simpa [weights,Nat.add_comm] using Nat.pow_le_pow_right (by decide : 0<2) sum
  have h4 : ∀ x∈weights (source rs),4≤x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_trans hr2 (hT j hj))
  have gt := RunLeading.no_equal_moments _ _ h4 (by simpa [weights] using hm)
    (by simpa [weights] using card) product
  omega
#print axioms separated_no_collision
end AdjacentMoments.RunMasks
