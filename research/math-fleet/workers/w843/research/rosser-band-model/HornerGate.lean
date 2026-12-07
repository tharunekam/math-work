import ChargedBandModel
import HornerCertificate

namespace Fleet687.Rosser.HornerBound

def parityBit (p : Bool) : ℕ := if p then 1 else 0

private theorem even_phase (p : Bool) (k : ℕ) :
    afterSelections p k=false ↔ (parityBit p+k)%2=0 := by
  induction k generalizing p with
  | zero => cases p <;> decide
  | succ k ih =>
    have same : (parityBit (!p)+k)%2=(parityBit p+(k+1))%2 := by
      cases p <;> simp only [parityBit,Bool.not_false,Bool.not_true,if_true,if_false] <;> omega
    rw [afterSelections,ih,same]

private theorem gate_threshold (D s c k : ℕ) (cp : 0<c) (kp : 0<k) :
    5*D<5*(s+k*c)+12*c ↔ (5*D-(12*c+5*s))/(5*c)+1≤k := by
  have positive : 0<5*c := by omega
  have rearrange : 5*(s+k*c)+12*c = (12*c+5*s)+k*(5*c) := by ring
  rw [rearrange]
  by_cases early : 5*D<12*c+5*s
  · rw [Nat.sub_eq_zero_of_le early.le,Nat.zero_div]
    omega
  · have exactDifference := Nat.sub_add_cancel (Nat.le_of_not_gt early)
    have counted := Nat.div_lt_iff_lt_mul (x:=5*D-(12*c+5*s)) (y:=k) positive
    omega

private theorem gate_iff (D c s k : ℕ) (p : Bool) :
    bandHit false (levelGate D) p s c k=true ↔
      (parityBit p+k)%2=0 ∧ 5*D<5*(s+k*c)+12*c := by
  rw [bandHit,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨hp,hg⟩
    exact ⟨(even_phase p k).mp (by simpa using hp), of_decide_eq_true hg⟩
  · rintro ⟨hp,hg⟩
    exact ⟨by simpa using (even_phase p k).mpr hp, decide_eq_true hg⟩

/-- The native cell's explicit division formula returns the genuine first
discard for any incoming cost and either parity. -/
theorem original_first_rank (D c s : ℕ) (cp : 0<c) (p : Bool) :
    FirstHit (bandHit false (levelGate D) p s c) (Horner.firstRank D c (parityBit p) s) := by
  let t := (5*D-(12*c+5*s))/(5*c)+1
  have pos : 0<t := Nat.succ_pos _
  change FirstHit _ (t+(parityBit p+t)%2)
  refine ⟨by omega, (gate_iff _ _ _ _ _).mpr ⟨by omega,?_⟩, ?_⟩
  · exact (gate_threshold D s c _ cp (by omega)).mpr (by change t≤_; omega)
  · intro i live early
    cases yes : bandHit false (levelGate D) p s c i with
    | false => rfl
    | true =>
      obtain ⟨even, trigger⟩ := (gate_iff D c s i p).mp yes
      have before := (gate_threshold D s c i cp live).mp trigger
      change t≤i at before
      omega

private theorem flipped_phase (p : Bool) (k : ℕ) :
    afterSelections (!p) k = !(afterSelections p k) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => exact ih (!p)

/-- Complementing the input parity converts the odd-stop computation to the
same native even-stop row; all individual comparisons are preserved. -/
theorem opposite_gate (g : Gate) (p : Bool) (s c k : ℕ) :
    bandHit true g p s c k = bandHit false g (!p) s c k := by
  simp only [bandHit,flipped_phase]
  cases afterSelections p k <;> rfl

theorem after_bit (p : Bool) (k : ℕ) :
    parityBit (afterSelections p k) = (parityBit p+k)%2 := by
  have even := even_phase p k
  cases val : afterSelections p k with
  | false => exact (even.mp val).symm
  | true =>
    have nz : (parityBit p+k)%2≠0 := by
      intro h
      have bad := val.symm.trans (even.mpr h)
      cases bad
    change 1=_
    omega

theorem rank_at_capped_cost (D c s bit : ℕ) :
    Horner.firstRank D c bit (min D s) = Horner.firstRank D c bit s := by
  by_cases h : s≤D
  · rw [Nat.min_eq_right h]
  · rw [Nat.min_eq_left (by omega : D≤s)]
    have one : 5*D-(12*c+5*D)=0 := by omega
    have two : 5*D-(12*c+5*s)=0 := by omega
    simp only [Horner.firstRank,one,two]

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.original_first_rank
#print axioms Fleet687.Rosser.HornerBound.opposite_gate
#print axioms Fleet687.Rosser.HornerBound.after_bit
#print axioms Fleet687.Rosser.HornerBound.rank_at_capped_cost
