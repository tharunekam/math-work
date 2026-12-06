import W51WallReverse
import W51ForcedHalf

/-! Spatial support expands by exactly one site per step for a nonzero
finite row. The equivalence in this module also covers the zero row
and arbitrary boundary forcing by using support bounds. -/
namespace W51.WallSupport

open W51.ForcedHalf W51.WallReverse

def Bounded (x : Nat → Bool) (W : Nat) := ∀ j, W≤j → x j=false

private theorem forward {w X} (ex : Evolves w X) (t W : Nat) (bound : Bounded (X t) W) :
    Bounded (X (t+1)) (W+1) := by
  intro j high
  cases j with
  | zero => omega
  | succ j =>
    rw [ex.2,bound (j+2) (by omega),bound (j+1) (by omega),bound j (by omega)] <;> rfl

theorem finite_time {w X} (ex : Evolves w X) (K : Nat) (init : Bounded (X 0) K) (t : Nat) :
    Bounded (X t) (K+t) := by
  induction t with
  | zero => exact init
  | succ t ih => exact forward ex t (K+t) ih

private theorem backward {w X} (ex : Evolves w X) (t W : Nat) (finite : ∃ K, Bounded (X t) K)
    (after : Bounded (X (t+1)) (W+1)) : Bounded (X t) W := by
  intro j high
  cases value : X t j with
  | false => rfl
  | true =>
    have eq := ex.2 t j
    rw [after (j+1) (by omega),value,Bool.or_true] at eq
    have black : X t (j+2)=true := by
      cases v : X t (j+2) with
      | false => rw [v] at eq; contradiction
      | true => rfl
    obtain ⟨K,earlier⟩ := finite
    have ray := black_tail ex t (j+2) (fun i hi => after i (by omega)) black K
    rw [earlier (j+2+K) (by omega)] at ray
    contradiction

/-- An arbitrary forced k-step predecessor of a width-M+k row has
width at most M whenever the predecessor has finite support. -/
theorem width_iff {w X} (ex : Evolves w X) (M k : Nat) (finite : ∃ K, Bounded (X 0) K) :
    Bounded (X 0) M ↔ Bounded (X k) (M+k) := by
  constructor
  · exact fun h => finite_time ex M h k
  · obtain ⟨K,init⟩ := finite
    induction k with
    | zero => exact fun h => h
    | succ k ih =>
      intro h
      apply ih
      exact backward ex k (M+k) ⟨K+k,finite_time ex K init k⟩ h

#print axioms finite_time
#print axioms width_iff
end W51.WallSupport
