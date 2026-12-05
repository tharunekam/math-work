import DenseSides

namespace Erdos142Interval90.ExactPopulation
open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.Orientation

/-- Keep the first k selected indices in their physical order. -/
def takePoints (s : Nat → Bool) (k i : Nat) : Bool :=
  s i && decide (prefixCount s i < k)

theorem count_taken (s : Nat → Bool) (k n : Nat) :
    prefixCount (takePoints s k) n = min k (prefixCount s n) := by
  induction n with
  | zero => simp [prefixCount]
  | succ n ih =>
    simp only [prefixCount,ih]
    cases hn : s n with
    | false => simp [takePoints,hn]
    | true =>
      by_cases small : prefixCount s n < k
      · simp [takePoints,hn,small,Nat.min_def]
        split <;> split <;> omega
      · have low : k ≤ prefixCount s n := by omega
        have next : k ≤ prefixCount s n+1 := by omega
        simp [takePoints,hn,small,Nat.min_eq_left low,Nat.min_eq_left next]

theorem free_of_subselection {t s : Nat → Bool} {n : Nat}
    (free : Free s n) (sub : ∀ i, t i = true → s i = true) : Free t n := by
  intro a d pos inside h0 h1 h2 h3
  exact free a d pos inside (sub _ h0) (sub _ h1) (sub _ h2) (sub _ h3)

theorem take_exact {s : Nat → Bool} {n k : Nat} (free : Free s n) (enough : k ≤ count s 0 n) :
    Free (takePoints s k) n ∧ count (takePoints s k) 0 n = k := by
  constructor
  · apply free_of_subselection free
    intro i h
    simp only [takePoints,Bool.and_eq_true] at h
    exact h.1
  · rw [←prefix_count, count_taken, prefix_count, Nat.min_eq_left enough]

/-- Equality of each population suffices for the three SAT instances. The argument
first takes exactly 41 points, then uses physical reversal to put the dense side first. -/
theorem upper90_iff_three
    (extreme : ∀ v : Nat → Bool, Free v 90 → 24 ≤ count (part v 0) 0 45 → count v 0 90 ≤ 39) :
    (∀ s : Nat → Bool, Free s 90 → count s 0 90 ≤ 40) ↔
    (∀ k ∈ [21,22,23], ∀ s : Nat → Bool, Free s 90 →
      count (part s 0) 0 45 = k → count (part s 1) 0 45 = 41-k → False) := by
  constructor
  · intro upper k listed s free he ho
    have split := count_split s 0 45
    change count s 0 90 = count (part s 0) 0 45 + count (part s 1) 0 45 at split
    have total := upper s free
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
    omega
  · intro excluded s free
    apply Nat.le_of_not_lt
    intro high
    let t := takePoints s 41
    obtain ⟨ft,ct⟩ := take_exact free (by omega : 41 ≤ count s 0 90)
    change Free t 90 at ft
    change count t 0 90 = 41 at ct
    have deny (v : Nat → Bool) (fv : Free v 90) (total : count v 0 90 = 41)
        (dense : 21 ≤ count (part v 0) 0 45) : False := by
      obtain ⟨small,_⟩ := sides_of_forty extreme fv (by omega)
      have listed : count (part v 0) 0 45 ∈ [21,22,23] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false]; omega
      have split := count_split v 0 45
      change count v 0 90 = count (part v 0) 0 45 + count (part v 1) 0 45 at split
      exact excluded _ listed v fv rfl (by omega)
    rcases dense_residue_of_41 (by omega : 41 ≤ count t 0 90) with he | ho
    · exact deny t ft ct he
    · have reflected := reflected_even_count t 45
      change count (part (reflect 90 t) 0) 0 45 = count (part t 1) 0 45 at reflected
      have same := count_reflect t 90 0 90 (by omega)
      change count (reflect 90 t) 0 90 = count t 0 90 at same
      exact deny (reflect 90 t) (free_reflect ft) (by omega) (by omega)

#print axioms count_taken
#print axioms take_exact
#print axioms upper90_iff_three
end Erdos142Interval90.ExactPopulation
