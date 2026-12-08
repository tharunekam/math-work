prelude
import Support26407ChainGeometry
import Support26407PackingFloor

/-! Soundness of the finite continuation search along an ordered physical supplier
chain. Each transition updates the exact Euler ratio and the used-anchor mask. -/
namespace Support26407ChainStep
open Force8191Euler Support26407PackingMass Support26407PackingCosts Support26407ChainGeometry

structure Search where
  anchors : List Nat
  multipliers : List Nat
  cutoff : Nat
  forbidden : List Nat
  composite : Nat → Bool

structure Node where
  q : Nat
  num : Nat
  den : Nat
  used : Nat

/-- Bit zero corresponds to the first anchor, as in the row certificates. -/
def anchorMask (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: as => 2 * anchorMask k as + (if a ∣ k then 1 else 0)

def next (c : Search) (s : Node) (k : Nat) : Node :=
  let p := k*s.q-1
  ⟨p, s.num*(p+1), s.den*p, s.used ||| anchorMask k c.anchors⟩

def eligible (c : Search) (s : Node) (k : Nat) : Prop :=
  let p := (next c s k).q
  p ∉ c.forbidden ∧ (p+1)*s.num < 2*s.den*p ∧ c.composite p = false ∧
    s.used &&& anchorMask k c.anchors = 0

instance (c : Search) (s : Node) (k : Nat) : Decidable (eligible c s k) := by
  unfold eligible
  infer_instance

/-- Appending the actual supplier to the known list preserves the two
integer fields used by the finite Euler test. -/
theorem next_exact (c : Search) (s : Node) (k : Nat) (known : List Nat)
    (num : s.num = eulerNum known) (den : s.den = known.prod) :
    (next c s k).num = eulerNum (known ++ [(next c s k).q]) ∧
    (next c s k).den = (known ++ [(next c s k).q]).prod := by
  simp [next, num, den, eulerNum, List.map_append, List.prod_append]

/-- Physical balance supplies the strict Euler filter at every covered
edge when the stored fields represent the current known product. -/
theorem eligible_of_physical (c : Search) (s : Node) (k : Nat)
    {u v : Nat} (hu : 0 < u) (hv : 0 < v) (V known rest : List Nat)
    (positive : ∀ p ∈ V, 0 < p)
    (part : V.Perm ((known ++ [(next c s k).q]) ++ rest))
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod)
    (num : s.num = eulerNum known) (den : s.den = known.prod)
    (allowed : (next c s k).q ∉ c.forbidden)
    (possible : c.composite (next c s k).q = false)
    (unique : s.used &&& anchorMask k c.anchors = 0) : eligible c s k := by
  refine ⟨allowed, ?_, possible, unique⟩
  rw [num, den]
  have b := Support26407PackingFloor.strict_core hu hv V
    (known ++ [(next c s k).q]) rest positive part balance
  simpa [eulerNum, List.map_append, List.prod_append,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using b

/-- A depth-limited cover for a physical supplier chain. At a small edge
the actual multiplier must belong to the finite list and pass the filters.
At the depth limit or a large edge, the unrestricted geometric proof
accounts for all subsequent edges without any further sieve assumption. -/
inductive Covered (c : Search) : Nat → Node → List Nat → Prop
  | bottom (s : Node) (tail : List Nat) (steps : SupplierSteps s.q tail) : Covered c 0 s tail
  | nil {d : Nat} (s : Node) : Covered c (d+1) s []
  | small {d : Nat} (s : Node) (k : Nat) (tail : List Nat) (two : 2 ≤ k) (bounded : k ≤ c.cutoff)
      (listed : k ∈ c.multipliers) (passes : eligible c s k)
      (rest : Covered c d (next c s k) tail) :
      Covered c (d+1) s ((next c s k).q :: tail)
  | large {d : Nat} (s : Node) (k : Nat) (tail : List Nat) (two : 2 ≤ k) (above : c.cutoff < k)
      (rest : SupplierSteps (next c s k).q tail) :
      Covered c (d+1) s ((next c s k).q :: tail)

theorem Covered.steps {c : Search} {d : Nat} {s : Node} {tail : List Nat}
    (h : Covered c d s tail) : SupplierSteps s.q tail := by
  induction h with
  | bottom _ _ steps => exact steps
  | nil => trivial
  | small s k tail two _ _ _ _ ih => exact ⟨⟨k,two,rfl⟩, ih⟩
  | large s k tail two _ rest => exact ⟨⟨k,two,rfl⟩, rest⟩

/-- To cover an actual supplier path it suffices to verify the local small
edge rule on the states encountered. The geometric cutoff needs no transition
of the auxiliary invariant. -/
theorem cover_of_steps (c : Search) (d : Nat) (valid : Node → List Nat → Prop)
    (advance : ∀ s k tail, valid s ((next c s k).q :: tail) → 2 ≤ k → k ≤ c.cutoff →
      k ∈ c.multipliers ∧ eligible c s k ∧ valid (next c s k) tail)
    (s : Node) (tail : List Nat) (actual : valid s tail) (steps : SupplierSteps s.q tail) :
    Covered c d s tail := by
  induction d generalizing s tail with
  | zero => exact .bottom s tail steps
  | succ d ih =>
    cases tail with
    | nil => exact .nil s
    | cons p tail =>
      obtain ⟨⟨k, hk, edge⟩, rest⟩ := steps
      have eq : p = (next c s k).q := edge
      subst p
      by_cases h : k ≤ c.cutoff
      · obtain ⟨listed, passes, nextValid⟩ := advance s k tail actual hk h
        exact .small s k tail hk h listed passes (ih _ _ nextValid rest)
      · exact .large s k tail hk (Nat.lt_of_not_ge h) rest

def largest (base : Nat) (value : Nat → Nat) : List Nat → Nat
  | [] => base
  | k :: ks => max (value k) (largest base value ks)

private theorem base_le (base : Nat) (value : Nat → Nat) (ks : List Nat) :
    base ≤ largest base value ks := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih => exact Nat.le_trans ih (Nat.le_max_right ..)

private theorem mem_le (base : Nat) (value : Nat → Nat) {k : Nat} (ks : List Nat) (mem : k ∈ ks) :
    value k ≤ largest base value ks := by
  induction ks with
  | nil => simp at mem
  | cons p ps ih =>
    obtain rfl | tail := List.mem_cons.mp mem
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

def price (c : Search) : Nat → Node → Nat
  | 0, s => ceilUnits (2*L) (s.q-1)
  | d+1, s =>
    min (ceilUnits (2*L) (s.q-1)) (ceilUnits L (s.q-1) +
      largest (ceilUnits (2*L) ((c.cutoff+1)*(s.q-1)))
        (fun k => if eligible c s k then price c d (next c s k) else 0) c.multipliers)

/-- A recursive price never exceeds its unrestricted geometric bound. -/
theorem price_le_unrestricted (c : Search) (d : Nat) (s : Node) :
    price c d s ≤ ceilUnits (2*L) (s.q-1) := by
  cases d with
  | zero => exact Nat.le_refl _
  | succ d => exact Nat.min_le_left ..

/-- The enumeration can discard any remaining portion whose unrestricted
bounds all lie below the current maximum, including ineligible edges. -/
theorem skip_bounded (c : Search) (d : Nat) (s : Node) (current : Nat) (ks : List Nat)
    (cheap : ∀ k ∈ ks, ceilUnits (2*L) ((next c s k).q-1) ≤ current) :
    largest current (fun k => if eligible c s k then price c d (next c s k) else 0) ks = current := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have tail := ih (fun j h => cheap j (List.mem_cons_of_mem k h))
    rw [largest, tail]
    apply Nat.max_eq_right
    by_cases h : eligible c s k
    · rw [if_pos h]
      exact Nat.le_trans (price_le_unrestricted ..) (cheap k (List.mem_cons_self ..))
    · rw [if_neg h]
      exact Nat.zero_le _

/-- At every search depth, the computed price bounds the sum of the actual
canonical charges, including every prime beyond the depth cutoff. -/
theorem price_sound (c : Search) (d : Nat) (outside : List Nat) {s : Node} {tail : List Nat}
    (hq : 1 < s.q) (inside : s.q :: tail ⊆ outside) (path : Covered c d s tail) :
    mass (cost outside) (s.q :: tail) ≤ price c d s * denominator outside := by
  induction d generalizing s tail with
  | zero => exact unrestricted hq inside path.steps
  | succ d ih =>
    rw [price, ← Nat.mul_min_mul_right]
    apply Nat.le_min_of_le_of_le (unrestricted hq inside path.steps)
    rw [Nat.add_mul]
    have root := root_charge hq (inside (List.mem_cons_self ..))
    cases path with
    | nil =>
      change cost outside _ + 0 ≤ _ + _
      exact Nat.add_le_add root (Nat.zero_le _)
    | small s k tail two _ listed passes rest =>
      change cost outside s.q + mass (cost outside) ((next c s k).q::tail) ≤ _ + _
      apply Nat.add_le_add root
      have tailInside : (next c s k).q :: tail ⊆ outside :=
        fun _ x => inside (List.mem_cons_of_mem _ x)
      have size : 2*2 ≤ k*s.q := Nat.mul_le_mul two hq
      have hp : 1 < (next c s k).q := by change 1 < k*s.q-1; omega
      have bound := ih hp tailInside rest
      have entry := mem_le (ceilUnits (2*L) ((c.cutoff+1)*(s.q-1)))
        (fun j => if eligible c s j then price c d (next c s j) else 0) c.multipliers listed
      simp only [if_pos passes] at entry
      exact Nat.le_trans bound (Nat.mul_le_mul_right _ entry)
    | large s k tail two above rest =>
      change cost outside s.q + mass (cost outside) ((next c s k).q::tail) ≤ _ + _
      apply Nat.add_le_add root
      have tailInside : (next c s k).q :: tail ⊆ outside :=
        fun _ x => inside (List.mem_cons_of_mem _ x)
      have bound := above_cutoff hq two above (p := (next c s k).q) rfl tailInside rest
      exact Nat.le_trans bound (Nat.mul_le_mul_right _ (base_le ..))

#print axioms eligible_of_physical
#print axioms skip_bounded
#print axioms price_sound
end Support26407ChainStep
