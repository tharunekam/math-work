import Std

namespace Ramsey552.GadgetMatching

/-- Incidences of the original graph and the local dummy slots. Tokens
outside the degree and dummy counts never occur in the matching laws. -/
inductive Token where
  | port (vertex index : Nat)
  | dummy (vertex index : Nat)
  deriving DecidableEq

def Valid (n : Nat) (degree spare : Nat → Nat) : Token → Prop
  | .port v i => v < n ∧ i < degree v
  | .dummy v j => v < n ∧ j < spare v

/-- One mate per valid token, with symmetry and the exact two possible
gadget adjacency types. External port partners are predetermined by the
original edges of the graph. -/
structure PerfectMate (n : Nat) (degree spare : Nat → Nat)
    (opposite : Nat → Nat → Nat × Nat) where
  mate : Token → Token
  involutive : ∀ a, Valid n degree spare a → mate (mate a) = a
  onPort : ∀ v i, v < n → i < degree v →
    mate (.port v i) = .port (opposite v i).1 (opposite v i).2 ∨
      ∃ j < spare v, mate (.port v i) = .dummy v j
  onDummy : ∀ v j, v < n → j < spare v →
    ∃ i < degree v, mate (.dummy v j) = .port v i

def count : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => count n f + f n

private theorem count_congr (n : Nat) {f g : Nat → Nat}
    (h : ∀ i < n, f i = g i) : count n f = count n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem count_const (n c : Nat) : count n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [count]
  | succ n ih => simp [count, ih, Nat.add_mul]

private theorem count_add (n : Nat) (f g : Nat → Nat) :
    count n (fun i => f i+g i) = count n f + count n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [count, ih]; omega

private theorem count_swap (n m : Nat) (a : Nat → Nat → Nat) :
    count n (fun i => count m (a i)) = count m (fun j => count n (fun i => a i j)) := by
  induction n with
  | zero => simp only [count, count_const, Nat.mul_zero]
  | succ n ih => simp only [count, count_add, ih]

private theorem indicator (n x : Nat) :
    count n (fun i => if i=x then 1 else 0) = if x<n then 1 else 0 := by
  induction n with
  | zero => simp [count]
  | succ n ih => simp only [count, ih]; split <;> split <;> split <;> omega

def selected (mate : Token → Token) (v i : Nat) : Nat :=
  match mate (.port v i) with
  | .port _ _ => 1
  | .dummy _ _ => 0

/-- The extracted edge indicator is symmetric on matched crossings. -/
theorem oppositeSelected {n : Nat} {deg spare : Nat → Nat} {opp : Nat → Nat → Nat × Nat}
    (M : PerfectMate n deg spare opp) {v i : Nat} (hv : v<n) (hi : i<deg v)
    (h : selected M.mate v i = 1) :
    selected M.mate (opp v i).1 (opp v i).2 = 1 := by
  rcases M.onPort v i hv hi with cross | ⟨j,_,localMatch⟩
  · have reverse := M.involutive (.port v i) ⟨hv,hi⟩
    rw [cross] at reverse
    simp [selected, reverse]
  · simp [selected, localMatch] at h

/-- The exact prescribed-degree projection of a perfect matching.
This includes empty vertex clouds and zero spare slots. -/
theorem extractedDegree {n : Nat} {deg spare : Nat → Nat} {opp : Nat → Nat → Nat × Nat}
    (M : PerfectMate n deg spare opp) {v : Nat} (hv : v<n) :
    count (deg v) (selected M.mate v) + spare v = deg v := by
  let a := fun i j => if M.mate (.port v i) = .dummy v j then 1 else 0
  have row (i : Nat) (hi : i<deg v) : selected M.mate v i + count (spare v) (a i) = 1 := by
    rcases M.onPort v i hv hi with cross | ⟨k,hk,localMatch⟩
    · have zero : a i = fun _ => 0 := by funext j; simp [a, cross]
      simp [selected, cross, zero, count_const]
    · have eq : a i = fun j => if j=k then 1 else 0 := by
        funext j
        simp [a, localMatch, eq_comm]
      simp [selected, localMatch, eq, indicator, hk]
  have column (j : Nat) (hj : j<spare v) : count (deg v) (fun i => a i j) = 1 := by
    rcases M.onDummy v j hv hj with ⟨k,hk,hdummy⟩
    have reverse := M.involutive (.dummy v j) ⟨hv,hj⟩
    rw [hdummy] at reverse
    have value (i : Nat) (hi : i<deg v) : a i j = if i=k then 1 else 0 := by
      by_cases eq : i=k
      · subst i; simp [a, reverse]
      · have notMate : M.mate (.port v i) ≠ .dummy v j := by
          intro matched
          have back := M.involutive (.port v i) ⟨hv,hi⟩
          rw [matched, hdummy] at back
          exact eq (Token.port.inj back).2.symm
        simp [a, notMate, eq]
    rw [count_congr _ value, indicator, if_pos hk]
  have sumRows := count_congr (deg v) row
  rw [count_add, count_swap, count_congr _ column, count_const, count_const] at sumRows
  simpa only [Nat.mul_one] using sumRows

#print axioms oppositeSelected
#print axioms extractedDegree

end Ramsey552.GadgetMatching
