import BoundaryComposition

namespace Erdos142Interval90.Boundary.Rank
open FourTermInterval FourTermInterval.Extrema

/-- Count upward-closed tests passed by a projection of an availability mask. -/
def value : List Pages → Nat → Nat
  | [], _ => 0
  | p :: ps, address => (if p.lookup address then 1 else 0) + value ps address

def address (n : Nat) (site : Nat → Nat) (word : Nat) : Nat :=
  mask (fun i => word.testBit (site i)) 0 n

theorem value_mono {n : Nat} {site : Nat → Nat} {a b : Nat}
    (inc : ∀ i < n, a.testBit (site i) = true → b.testBit (site i) = true)
    (planes : List Pages) (closed : ∀ p ∈ planes, Closed p.packed n) :
    value planes (address n site a) ≤ value planes (address n site b) := by
  induction planes with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    have rest := ih (fun q hq => closed q (List.mem_cons_of_mem _ hq))
    have grows : p.lookup (address n site a) = true → p.lookup (address n site b) = true := by
      intro ha
      rw [p.lookup_correct] at ha ⊢
      exact monotone (closed p (by simp)) (fun i => a.testBit (site i))
        (fun i => b.testBit (site i)) inc ha
    cases ha : p.lookup (address n site a) with
    | false =>
      cases hb : p.lookup (address n site b) <;> simp [value, ha, hb] <;> omega
    | true =>
      have hb := grows ha
      simpa [value, ha, hb] using rest

def improves (n : Nat) (site : Nat → Nat) (planes : List Pages) (w : Nat) : Bool :=
  decide (value planes (address n site (allowed w)) <
    value planes (address n site (mirrorEarly w)))

/-- A pair of compatible physical halves would give a strict cycle of natural numbers. -/
theorem exclude {n : Nat} {site : Nat → Nat} {planes : List Pages}
    (bounds : ∀ i < n, site i < 22) (closed : ∀ p ∈ planes, Closed p.packed n)
    {s : Nat → Bool} (free : Free s 90)
    (left : improves n site planes (mask s 0 45) = true)
    (right : improves n site planes (mask (reversed s) 0 45) = true) : False := by
  let a := mask s 0 45
  let b := mask (reversed s) 0 45
  have forward : value planes (address n site (mirrorEarly b)) ≤
      value planes (address n site (allowed a)) := by
    apply value_mono (planes := planes) (closed := closed)
    intro i hi hit
    change (mirrorEarly (mask (reversed s) 0 45)).testBit (site i) = true at hit
    rw [mirror_back, mask_testBit _ _ _ _ (bounds i hi)] at hit
    exact allowed_at free (bounds i hi) hit
  have backward : value planes (address n site (mirrorEarly a)) ≤
      value planes (address n site (allowed b)) := by
    apply value_mono (planes := planes) (closed := closed)
    intro i hi hit
    change (mirrorEarly (mask s 0 45)).testBit (site i) = true at hit
    rw [mirror_front, mask_testBit _ _ _ _ (bounds i hi)] at hit
    exact allowed_at (reversed_free free) (bounds i hi) hit
  have riseA : value planes (address n site (allowed a)) <
      value planes (address n site (mirrorEarly a)) := of_decide_eq_true left
  have riseB : value planes (address n site (allowed b)) <
      value planes (address n site (mirrorEarly b)) := of_decide_eq_true right
  omega

end Erdos142Interval90.Boundary.Rank
