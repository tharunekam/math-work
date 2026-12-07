import PackedOrbit

namespace Rule30LeftSeed

open Rule30Packed

/-- Low-bit truncation is optional on the initial row. Every later state is clipped. -/
def run (width seed : Nat) : Nat → Nat
  | 0 => seed
  | t+1 => next (run width seed t) % 2^width

def full (seed : Nat) : Nat → Nat
  | 0 => seed
  | t+1 => next (full seed t)

/-- An unbounded physical Rule 30 orbit, with site zero at bit zero of the initial row. -/
def physical (seed t : Nat) (z : Int) : Bool := read (full seed t) (z+(t:Int))

theorem physical_rule (seed t : Nat) (z : Int) :
    physical seed (t+1) z =
      (physical seed t (z-1) ^^ (physical seed t z || physical seed t (z+1))) := by
  unfold physical
  rw [full, read_next]
  have l : z + ((t+1:Nat):Int) - 2 = z-1+(t:Int) := by omega
  have m : z + ((t+1:Nat):Int) - 1 = z+(t:Int) := by omega
  have r : z + ((t+1:Nat):Int) = z+1+(t:Int) := by omega
  rw [l,m,r]

private theorem read_mod (width row : Nat) (z : Int) (hz : z < (width:Int)) :
    read (row % 2^width) z = read row z := by
  by_cases h : 0 ≤ z
  · have i : z.toNat < width := by omega
    simp [Rule30Packed.read, h, Nat.testBit_mod_two_pow, i]
  · simp [Rule30Packed.read,h]

theorem exact_prefix (width seed t : Nat) (z : Int) (hz : z < (width:Int)) :
    read (run width seed t) z = read (full seed t) z := by
  induction t generalizing z with
  | zero => rfl
  | succ t ih =>
    rw [run, full, read_mod _ _ _ hz, read_next, read_next]
    rw [ih (z-2) (by omega), ih (z-1) (by omega), ih z hz]

theorem bit_correct (w s t j : Nat) (hj : j<w) :
    (run w s t).testBit j = physical s t ((j:Int)-(t:Int)) := by
  have e := exact_prefix w s t (j:Int) (by omega)
  simpa [Rule30Packed.read, physical] using e

theorem run_add (w s n m : Nat) : run w s (n+m) = run w (run w s n) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (fun z => next z % 2^w) ih

theorem from_return (w s p : Nat) (h : run w s p = s) (n : Nat) :
    run w s (n % p) = run w s n := by
  have loop (q : Nat) : run w s (p*q) = s := by
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ,run_add,ih,h]
  calc
    run w s (n%p) = run w (run w s (p*(n/p))) (n%p) := by rw [loop]
    _ = run w s (p*(n/p)+n%p) := (run_add _ _ _ _).symm
    _ = run w s n := by rw [Nat.add_comm, Nat.mod_add_div]

/-- Checked cyclic samples imply the indicated infinite moving trace. -/
theorem repeat_trace (w s j p v : Nat) (hj : j<w) (hp : 0<p)
    (ret : run w s p = s)
    (sample : ∀ i : Fin p, (run w s i.val).testBit j = v.testBit i.val) (n : Nat) :
    physical s n ((j:Int)-(n:Int)) = v.testBit (n%p) := by
  rw [← bit_correct w s n j hj, ← from_return w s p ret n]
  exact sample ⟨n%p,Nat.mod_lt _ hp⟩

theorem repeat_trace_after (w s j t p v : Nat) (hj : j<w) (hp : 0<p)
    (ret : run w (run w s t) p = run w s t)
    (sample : ∀ i : Fin p, (run w (run w s t) i.val).testBit j = v.testBit i.val)
    (n : Nat) :
    physical s (t+n) ((j:Int)-((t+n:Nat):Int)) = v.testBit (n%p) := by
  rw [← bit_correct w s (t+n) j hj, run_add, ← from_return _ _ _ ret n]
  exact sample ⟨n%p,Nat.mod_lt _ hp⟩

def HasEventualPeriod (f : Nat → Bool) (q : Nat) : Prop :=
  ∃ threshold, ∀ n, threshold ≤ n → f (n+q) = f n

theorem least_period_of_trace (f : Nat → Bool) (start p v : Nat) (hp : 0<p)
    (trace : ∀ n, f (start+n) = v.testBit (n%p))
    (primitive : ∀ q : Fin p, 0<q.val → ∃ i : Fin p,
      v.testBit ((i.val+q.val)%p) ≠ v.testBit i.val) :
    HasEventualPeriod f p ∧ ∀ q, 0<q → HasEventualPeriod f q → p≤q := by
  constructor
  · refine ⟨start, ?_⟩
    intro n hn
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_assoc, trace, trace, Nat.add_mod_right]
  · intro q hq hperiod
    apply Classical.byContradiction
    intro hsmall
    have small : q<p := by omega
    obtain ⟨threshold,hh⟩ := hperiod
    obtain ⟨i,hi⟩ := primitive ⟨q,small⟩ hq
    have big : threshold ≤ p*threshold := Nat.le_mul_of_pos_left _ hp
    have h := hh (start+(p*threshold+i.val)) (by omega)
    have assoc : start+(p*threshold+i.val)+q = start+(p*threshold+(i.val+q)) := by omega
    rw [assoc, trace, trace] at h
    simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt] at h
    exact hi h

end Rule30LeftSeed

#print axioms Rule30LeftSeed.physical_rule
#print axioms Rule30LeftSeed.exact_prefix
#print axioms Rule30LeftSeed.bit_correct
#print axioms Rule30LeftSeed.run_add
#print axioms Rule30LeftSeed.from_return
#print axioms Rule30LeftSeed.repeat_trace
#print axioms Rule30LeftSeed.repeat_trace_after
#print axioms Rule30LeftSeed.least_period_of_trace
