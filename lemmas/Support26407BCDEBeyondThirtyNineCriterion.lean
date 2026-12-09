prelude
import Support26407BCDEBeyondThirtyNineBox

namespace Support26407BCDEBeyondThirtyNineCriterion
open Force8191Euler Support26407PackingMass Support26407PackingPhysical
open Support26407PredecessorForcing Repeated41TailRows
open Support26407BCDEBeyondThirtyEightCriterion

set_option maxHeartbeats 16000000

private theorem positive {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (p : Nat) (hp : p ∈ V) : 0 < p :=
  Nat.lt_trans Nat.zero_lt_one (h.ordinary p hp).1.1

private theorem ordered_num (x y z f l : Nat) :
    x*(y*z)*f*l=(x*f*(y*z))*l := by ac_rfl

private theorem ordered_den (x y z f l : Nat) :
    2*x*f*(y*z)*l=2*(x*(y*z))*f*l := by ac_rfl

/-- For a two-element remainder, the larger ordinary factor contributes no
more reciprocal weight than the smaller. The two factors together are bounded by (m+3)/m. -/
theorem pair_upper {V K : List Nat} {u v seed m n : Nat} (h : Support V u v seed)
    (positiveN : 0 < n) (order : m ≤ n) (smaller : scaledNum K < scaledDen K)
    (part : V.Perm (K ++ [m,n])) : m ≤ Support26407BCDEBeyondThirtyNineBox.pairUpper K := by
  apply Classical.byContradiction
  intro no
  have diff : 0 < scaledDen K-scaledNum K := Nat.sub_pos_of_lt smaller
  have strict : 3*scaledNum K < (scaledDen K-scaledNum K)*m := by
    rw [Nat.mul_comm (scaledDen K - scaledNum K) m]
    exact (Nat.div_lt_iff_lt_mul diff).mp (Nat.lt_of_not_ge no)
  have sum : scaledNum K + (scaledDen K-scaledNum K) = scaledDen K := by omega
  have short : scaledNum K*(m+3) < scaledDen K*m := calc
    _ = scaledNum K*m + 3*scaledNum K := by rw [Nat.mul_add, Nat.mul_comm (scaledNum K) 3]
    _ < scaledNum K*m + (scaledDen K-scaledNum K)*m := Nat.add_lt_add_left strict _
    _ = scaledDen K*m := by rw [← Nat.add_mul, sum]
  have capacity : (m+1)*(n+1) ≤ (m+3)*n := by
    rw [Nat.mul_add_one, Nat.add_one_mul, Nat.add_mul, Nat.mul_comm 3 n]
    omega
  have head : scaledNum K*((m+1)*(n+1)) < scaledDen K*(m*n) := calc
    _ ≤ scaledNum K*((m+3)*n) := Nat.mul_le_mul_left _ capacity
    _ = (scaledNum K*(m+3))*n := by rw [Nat.mul_assoc]
    _ < (scaledDen K*m)*n := Nat.mul_lt_mul_of_pos_right short positiveN
    _ = scaledDen K*(m*n) := Nat.mul_assoc _ _ _
  have num : eulerNum (K ++ [m,n]) = eulerNum K*((m+1)*(n+1)) := by simp [eulerNum]
  have den : (K ++ [m,n]).prod = K.prod*(m*n) := by simp
  apply Support26407PackingMass.exclude (U := 0) (D := 1) h.binaryFloor h.otherFloor
    V (K++[m,n]) [] (positive h) (by simpa using part) (by decide) (fun _ => 0)
    (by simp) (by decide +kernel) _ h.balance
  rw [num, den, Nat.sub_zero]
  calc
    _ = (scaledNum K*((m+1)*(n+1)))*L := ordered_num _ _ _ _ _
    _ < (scaledDen K*(m*n))*L := Nat.mul_lt_mul_of_pos_right head (by decide : 0<L)
    _ = _ := ordered_den _ _ _ _ _

/-- For a sorted pair of outside primes, the smaller has no outside child.
Both primes are odd, so the larger prime cannot equal the smaller prime plus one. -/
private theorem no_ordered_pair {V K good divisors : List Nat} {u v seed m n : Nat}
    (h : Support V u v seed) (known : K ⊆ V) (kd : K.Nodup)
    (bounds : Checked K) (cert : Support26407BCDEBeyondThirtyNineBox.Checked K good divisors)
    (next : ∀ z ∈ good, Checked (K ++ [z])) (order : m ≤ n) (part : V.Perm (K ++ [m,n])) :
    False := by
  have baseLaws := Support26407FactorSupport.laws_of_seed h.distinct kd known
    h.child h.unique h.seedExclusive h.binaryCongruence
  have laws : Support26407FactorSupport.Laws V K [m,n] :=
    ⟨h.distinct,part,h.child,h.unique,baseLaws.blockedFive⟩
  have mm : m ∈ [m,n] := List.mem_cons_self
  have nn : n ∈ [m,n] := List.mem_cons_of_mem _ List.mem_cons_self
  have mv := Support26407FactorSupport.outside_mem laws mm
  have nv := Support26407FactorSupport.outside_mem laws nn
  have oddM := Support26407FactorForms.odd_prime (h.ordinary m mv).1 (h.ordinary m mv).2.1
  have oddN := Support26407FactorForms.odd_prime (h.ordinary n nv).1 (h.ordinary n nv).2.1
  have leaf : ∀ t ∈ [m,n], ¬ t ∣ m+1 := by
    intro t mem dv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have one : t ∣ 1 := (Nat.dvd_add_iff_right (Nat.dvd_refl t)).mpr dv
      exact (Nat.not_le_of_lt (h.ordinary t mv).1.1) (Nat.le_of_dvd (by decide) one)
    · have near := Nat.le_of_dvd (Nat.succ_pos m) dv
      have eq : t = m := by omega
      have same : m ∣ m+1 := eq ▸ dv
      have one : m ∣ 1 := (Nat.dvd_add_iff_right (Nat.dvd_refl m)).mpr same
      exact (Nat.not_le_of_lt (h.ordinary m mv).1.1) (Nat.le_of_dvd (by decide) one)
  obtain ⟨a,b,_,form⟩ := Support26407FactorForms.leaf_form laws h.ordinary h.squareFree mm leaf
  have hf : 0 < exceptionalFloor := by decide +kernel
  have lo : cutoff K < m := Support26407PackingFloor.outside_gt_floor
    (Nat.lt_of_lt_of_le hf h.binaryFloor) (Nat.lt_of_lt_of_le hf h.otherFloor)
    V K _ (positive h) part mm h.balance
  have hi := pair_upper h (positive h n nv) order bounds.smaller part
  have hit := Support26407BCDEBeyondThirtyNineBox.listed cert (h.ordinary m mv).1 lo hi form
  have disjoint := Support26407FactorSupport.out_not_core laws mm
  have nd : (K ++ [m]).Nodup := List.nodup_append.mpr
    ⟨kd, by simp, by intro z hz t ht eq; cases List.mem_singleton.mp ht; exact disjoint (eq ▸ hz)⟩
  have size := two_more h (add_known known mv) nd (next m hit)
  have total := part.length_eq
  simp only [List.length_append,List.length_cons,List.length_nil] at size total
  omega

/-- A checked core with its complete pair shortlist gains at least three
ordinary support entries, once each shortlisted extension requires two more. -/
theorem three_more {V K good divisors : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : K ⊆ V) (kd : K.Nodup) (bounds : Checked K)
    (cert : Support26407BCDEBeyondThirtyNineBox.Checked K good divisors)
    (next : ∀ z ∈ good, Checked (K ++ [z])) : K.length + 3 ≤ V.length := by
  have two := two_more h known kd bounds
  have part := split V K kd known
  have size := part.length_eq
  rw [List.length_append] at size
  cases eq : remainder V K with
  | nil => rw [eq] at size; simp only [List.length_nil] at size; omega
  | cons m rest =>
    cases rest with
    | nil => rw [eq] at size; simp only [List.length_cons,List.length_nil] at size; omega
    | cons n tl =>
      cases tl with
      | nil =>
        apply False.elim
        rw [eq] at part
        rcases Nat.le_total m n with le | le
        · exact no_ordered_pair h known kd bounds cert next le part
        · have swap : V.Perm (K++[n,m]) := part.trans ((List.Perm.swap n m []).append_left _)
          exact no_ordered_pair h known kd bounds cert next le swap
      | cons t rest' =>
        rw [eq] at size
        simp only [List.length_cons] at size
        omega

#print axioms pair_upper
#print axioms three_more
end Support26407BCDEBeyondThirtyNineCriterion
