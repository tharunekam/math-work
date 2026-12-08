import Init

namespace BinaryCofactorDensity

/-- Sum the values of a natural-valued function on [0,n). -/
def rangeSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rangeSum f n + f n

private theorem range_congr {f g : Nat → Nat} (n : Nat) (h : ∀ x, f x = g x) :
    rangeSum f n = rangeSum g n := by rw [funext h]

private theorem range_add (f g : Nat → Nat) (n : Nat) :
    rangeSum (fun x => f x + g x) n = rangeSum f n + rangeSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rangeSum (fun x => f x + g x) n + (f n + g n) =
      (rangeSum f n + f n) + (rangeSum g n + g n)
    omega

private theorem range_split (f : Nat → Nat) (a b : Nat) :
    rangeSum f (a+b) = rangeSum f a + rangeSum (fun r => f (a+r)) b := by
  induction b with
  | zero => simp [rangeSum]
  | succ b ih =>
    change rangeSum f (a+b) + f (a+b) =
      rangeSum f a + (rangeSum (fun r => f (a+r)) b + f (a+b))
    omega

private theorem zero_range (n : Nat) : rangeSum (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem columns (f : Nat → Nat) (m b : Nat) :
    rangeSum f (m*b) = rangeSum (fun r => rangeSum (fun j => f (m*j+r)) b) m := by
  induction b with
  | zero => exact (zero_range m).symm
  | succ b ih =>
    rw [Nat.mul_succ, range_split, ih]
    exact (range_add (fun r => rangeSum (fun j => f (m*j+r)) b)
      (fun r => f (m*b+r)) m).symm

/-- Choose the forbidden classes 5,7 or the permitted classes 1,3 modulo 8. -/
def classHit (bad : Bool) (x : Nat) : Nat :=
  if bad then (if x%8 = 5 ∨ x%8 = 7 then 1 else 0)
  else (if x%8 = 1 ∨ x%8 = 3 then 1 else 0)

private theorem eight_steps (bad : Bool) (m r : Nat) (odd : m%2 = 1) :
    rangeSum (fun j => classHit bad (m*j+r)) 8 = 2 := by
  have tab : ∀ bad : Bool, ∀ a b : Fin 8, a.val % 2 = 1 →
      rangeSum (fun j => classHit bad (a.val*j+b.val)) 8 = 2 := by decide +kernel
  let a : Fin 8 := ⟨m%8, Nat.mod_lt _ (by decide)⟩
  let b : Fin 8 := ⟨r%8, Nat.mod_lt _ (by decide)⟩
  have odd' : a.val%2 = 1 := by dsimp [a]; omega
  refine (range_congr 8 (g := fun j => classHit bad (a.val*j+b.val)) ?_).trans (tab bad a b odd')
  intro j
  unfold classHit
  have same : (m*j+r)%8 = (a.val*j+b.val)%8 := by
    dsimp [a,b]
    simp [Nat.add_mod, Nat.mul_mod]
  rw [same]

/-- The number of reduced residues in [0,m), the elementary definition of φ(m). -/
def coprimeCount (m : Nat) : Nat := rangeSum (fun r => if m.gcd r = 1 then 1 else 0) m

/-- Either pair occurs exactly twice per reduced residue modulo an odd modulus. -/
theorem two_classes (bad : Bool) (m : Nat) (odd : m%2 = 1) :
    rangeSum (fun x => if m.gcd x = 1 then classHit bad x else 0) (m*8) = 2*coprimeCount m := by
  rw [columns]
  have point (r : Nat) : rangeSum (fun j =>
      if m.gcd (m*j+r) = 1 then classHit bad (m*j+r) else 0) 8 =
      (if m.gcd r = 1 then 1 else 0) + (if m.gcd r = 1 then 1 else 0) := by
    by_cases h : m.gcd r = 1
    · simpa [h] using eight_steps bad m r odd
    · simp [h,zero_range]
  rw [range_congr m point, range_add]
  unfold coprimeCount
  omega

/-- Identify the elementary sum with the length of the actual filtered list. -/
theorem filter_length (f : Nat → Bool) (n : Nat) :
    ((List.range n).filter f).length = rangeSum (fun x => if f x then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    cases h : f n <;> simp [h,rangeSum]

def inClass (bad : Bool) (m x : Nat) : Bool :=
  decide (m.gcd x = 1) && decide (classHit bad x = 1)

/-- An explicit list of candidate residues, with no repeated representative. -/
theorem class_list_length (bad : Bool) (m : Nat) (odd : m%2 = 1) :
    ((List.range (m*8)).filter (inClass bad m)).length = 2*coprimeCount m := by
  rw [filter_length, ← two_classes bad m odd]
  apply range_congr
  intro x
  unfold inClass classHit
  cases bad <;> by_cases h : m.gcd x = 1 <;> simp [h] <;> split <;> simp_all

#print axioms class_list_length

end BinaryCofactorDensity
