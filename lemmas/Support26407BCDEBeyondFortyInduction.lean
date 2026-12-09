prelude
import Support26407BCDEBeyondFortyTree

namespace Support26407BCDEBeyondForty
open Force8191Euler Support26407PackingMass Support26407PackingPhysical
open Support26407PredecessorForcing Repeated41TailRows
open Support26407BCDEBeyondThirtyEightCriterion

set_option maxHeartbeats 16000000

private theorem prod_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (a * ·) ih
  | swap a b xs => simp [Nat.mul_left_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem exception_ratio {a u v : Nat} (hu : a ≤ u) (hv : a ≤ v) :
    (u+1)*(v+1)*(a*a) ≤ ((a+1)*(a+1))*(u*v) := by
  have one (x : Nat) (hx : a ≤ x) : (x+1)*a ≤ (a+1)*x := by
    rw [Nat.add_one_mul, Nat.add_one_mul, Nat.mul_comm x a]
    exact Nat.add_le_add_left hx _
  calc
    _ = ((u+1)*a)*((v+1)*a) := by ac_rfl
    _ ≤ ((a+1)*u)*((a+1)*v) := Nat.mul_le_mul (one u hu) (one v hv)
    _ = _ := by ac_rfl

private theorem positive {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (q : Nat) (hq : q ∈ V) : 0 < q :=
  Nat.lt_trans Nat.zero_lt_one (h.ordinary q hq).1.1

private theorem unit_mass (xs : List Nat) : mass (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => change 1 + mass (fun _ => 1) xs = xs.length+1; omega

/-- If at most k ordinary factors remain, charge one unit to each at a common
denominator equal to their least prime. The cleared balance yields the
integer upper bound kD/(D−A) for that prime. -/
theorem min_bound {V K rest : List Nat} {u v seed m k : Nat} (h : Support V u v seed)
    (part : V.Perm (K ++ rest)) (lengthBound : rest.length ≤ k)
    (least : ∀ t ∈ rest, m ≤ t) (deficit : scaledNum K < scaledDen K) :
    m ≤ Support26407BCDEBeyondFortyBox.minUpper K k := by
  apply Classical.byContradiction
  intro bad
  have diff := Nat.sub_pos_of_lt deficit
  have comparison : k*scaledDen K < (scaledDen K - scaledNum K)*m := by
    rw [Nat.mul_comm (scaledDen K-scaledNum K) m]
    exact (Nat.div_lt_iff_lt_mul diff).mp (Nat.lt_of_not_ge bad)
  have strict : scaledNum K*m < scaledDen K*(m-k) := by
    rw [Nat.mul_sub]
    rw [Nat.sub_mul, Nat.mul_comm k (scaledDen K)] at comparison
    omega
  have raw := product_bound rest m (fun _ => 1) (by simpa only [Nat.mul_one] using least)
  rw [unit_mass] at raw
  have massBound : (m-k)*eulerNum rest ≤ m*rest.prod :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left lengthBound m)) raw
  have fpos : 0 < exceptionalFloor := by decide +kernel
  have exPos := Nat.mul_pos (Nat.lt_of_lt_of_le fpos h.binaryFloor)
    (Nat.lt_of_lt_of_le fpos h.otherFloor)
  have tailPos : 0 < rest.prod := List.prod_pos_iff_forall_pos_nat.mpr
    (fun t ht => positive h t (part.mem_iff.mpr (List.mem_append_right _ ht)))
  have bal := h.balance
  have dp : V.prod = K.prod*rest.prod := (prod_perm part).trans List.prod_append
  have np : eulerNum V = eulerNum K*eulerNum rest := by
    simpa only [eulerNum,List.map_append,List.prod_append] using (prod_perm (part.map (fun t => t+1)))
  rw [dp,np] at bal
  have balance : eulerNum K*((u+1)*(v+1))*eulerNum rest = 2*K.prod*(u*v)*rest.prod := calc
    _ = (u+1)*(v+1)*(eulerNum K*eulerNum rest) := by ac_rfl
    _ = 2*u*v*(K.prod*rest.prod) := bal
    _ = _ := by ac_rfl
  exact Erdos1052.SupportContinuationMass.exclude tailPos exPos massBound
    (exception_ratio h.binaryFloor h.otherFloor) strict balance

private theorem nonempty {V K : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : K ⊆ V) (nd : K.Nodup) (deficit : scaledNum K < scaledDen K) :
    remainder V K ≠ [] := by
  intro empty
  exact Support26407PackingMass.exclude (U := 0) (D := 1) h.binaryFloor h.otherFloor
    V K [] (positive h) (empty ▸ split V K nd known) (by decide) (fun _ => 0)
    (by simp) (by decide +kernel)
    (Nat.mul_lt_mul_of_pos_right deficit (by decide : 0<L)) h.balance

/-- Every least remaining ordinary prime is a leaf. Its successor is even,
and no odd prime can lie strictly between an odd prime and its successor. -/
private theorem minimal_leaf {V K rest : List Nat} {u v seed m : Nat} (h : Support V u v seed)
    (laws : Support26407FactorSupport.Laws V K rest) (mm : m ∈ rest) (least : ∀ t∈rest,m≤t) :
    ∀ t∈rest, ¬t∣m+1 := by
  have mv := Support26407FactorSupport.outside_mem laws mm
  have oddM := Support26407FactorForms.odd_prime (h.ordinary m mv).1 (h.ordinary m mv).2.1
  intro t ht dv
  have tv := Support26407FactorSupport.outside_mem laws ht
  have oddT := Support26407FactorForms.odd_prime (h.ordinary t tv).1 (h.ordinary t tv).2.1
  have near := Nat.le_of_dvd (Nat.succ_pos m) dv
  have le := least t ht
  have eq : t = m := by omega
  have same : m∣m+1 := eq ▸ dv
  have one := (Nat.dvd_add_iff_right (Nat.dvd_refl m)).mpr same
  exact (Nat.not_le_of_lt (h.ordinary m mv).1.1) (Nat.le_of_dvd (by decide) one)

/-- A certificate of depth k excludes every physical remainder of cardinality
at most k; adding the least remaining prime decreases the depth by one. -/
theorem sound {V K : List Nat} {u v seed k : Nat} (h : Support V u v seed)
    (known : K ⊆ V) (nd : K.Nodup) (tree : Tree K k) : K.length + (k+1) ≤ V.length := by
  induction k generalizing K with
  | zero =>
    cases tree with
    | stop deficit =>
      have part := (split V K nd known).length_eq
      rw [List.length_append] at part
      have pos := List.length_pos_iff.mpr (nonempty h known nd deficit)
      omega
  | succ k ih =>
    cases tree with
    | branch deficit box child =>
      apply Classical.byContradiction
      intro fail
      let rest := remainder V K
      have laws := Support26407FactorSupport.laws_of_seed h.distinct nd known
        h.child h.unique h.seedExclusive h.binaryCongruence
      have part : V.Perm (K ++ rest) := laws.parts
      have size := part.length_eq
      rw [List.length_append] at size
      have short : rest.length ≤ k+1 := by omega
      have ne : rest ≠ [] := nonempty h known nd deficit
      let m := rest.min ne
      have mm : m ∈ rest := List.min_mem ne
      have least (t : Nat) (ht : t ∈ rest) : m ≤ t := List.min_le_of_mem ht
      have mv := Support26407FactorSupport.outside_mem laws mm
      have fresh := Support26407FactorSupport.out_not_core laws mm
      have hf : 0 < exceptionalFloor := by decide +kernel
      have low : cutoff K < m := Support26407PackingFloor.outside_gt_floor
        (Nat.lt_of_lt_of_le hf h.binaryFloor) (Nat.lt_of_lt_of_le hf h.otherFloor)
        V K rest (positive h) part mm h.balance
      have high := min_bound h part short least deficit
      obtain ⟨a,b,_,form⟩ := Support26407FactorForms.leaf_form laws h.ordinary h.squareFree
        mm (minimal_leaf h laws mm least)
      have hit := Support26407BCDEBeyondFortyBox.listed box (h.ordinary m mv).1 low high form
      have nextDistinct : (K++[m]).Nodup := List.nodup_append.mpr
        ⟨nd, by simp, by intro z hz t ht eq; cases List.mem_singleton.mp ht; exact fresh (eq ▸ hz)⟩
      have next := ih (add_known known mv) nextDistinct (child m hit)
      simp only [List.length_append,List.length_cons,List.length_nil] at next
      omega

#print axioms min_bound
#print axioms sound
end Support26407BCDEBeyondForty
