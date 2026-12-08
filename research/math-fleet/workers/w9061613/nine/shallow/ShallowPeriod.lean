import ShallowTables

namespace PentominoShallow

theorem flag_bound {p : Nat} (hp : p < 4) : (p ^^^ 1) < 4 := by
  have h : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem clear_column {p k : Nat} (hp : p<4) (hk : 4 ≤ k) : holesAt p k = 0 := by
  have h : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  have h0 : 0 ≠ k := by omega
  have h2 : 2 ≠ k := by omega
  have h3 : 3 ≠ k := by omega
  rcases h with rfl | rfl | rfl | rfl <;> simp_all [holesAt,pattern]

theorem periodic {p : Nat} (hp : p<4) (k : Nat) : prefix p (15+k) = prefix p (21+k) := by
  induction k with
  | zero => exact prefix_cycle_seed hp
  | succ k ih =>
    change next (prefix p (15+k)) (holesAt p (15+k)) = next (prefix p (21+k)) (holesAt p (21+k))
    rw [ih, clear_column (k := 15+k) hp (by omega), clear_column (k := 21+k) hp (by omega)]

def jointWidth (n p : Nat) : Bool :=
  ((List.range 4).any fun q => joins (prefix p (n-15)) (prefix q 13)) &&
  ((List.range 4).any fun q => joins (prefix (p ^^^ 1) (n-15)) (prefix q 13))

theorem at_table {n p : Nat} (hn : n≤36) (hp : p<4) : jointWidth n p = jointAt n p := by
  have right {s : List Nat} :
      ((List.range 4).any fun q => joins s (prefix q 13)) =
      ((List.range 4).any fun q => joins s (table q 13)) := by
    have h : List.range 4 = [0,1,2,3] := rfl
    simp only [h,List.any_cons,List.any_nil]
    rw [prefix_matches (p:=0) (by decide) 13 (by decide), prefix_matches (p:=1) (by decide) 13 (by decide),
        prefix_matches (p:=2) (by decide) 13 (by decide), prefix_matches (p:=3) (by decide) 13 (by decide)]
  unfold jointWidth jointAt
  rw [prefix_matches hp (n-15) (by omega),prefix_matches (flag_bound hp) (n-15) (by omega),right,right]

theorem periodic_joint {n p : Nat} (hn : 30≤n) (hp : p<4) : jointWidth n p = jointWidth (n+6) p := by
  have shift (q : Nat) (hq : q<4) : prefix q (n-15) = prefix q (n+6-15) := by
    rw [show n-15=15+(n-30) by omega, show n+6-15=21+(n-30) by omega, periodic hq]
  unfold jointWidth
  rw [shift p hp,shift (p ^^^ 1) (flag_bound hp)]

/-- On each nonzero residue class modulo six, no corner type and its transpose
can both traverse their adjacent clean five-deep edge strips. -/
theorem all_nonzero (n : Nat) : 30≤n → n%6≠0 → ∀ p<4, jointWidth n p = false := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro start residue p hp
    by_cases small : n≤35
    · have member : n ∈ ([31,32,33,34,35] : List Nat) := by
        simp
        omega
      have h := List.all_eq_true.mp (List.all_eq_true.mp finite_exclusions n member) p (List.mem_range.mpr hp)
      rw [at_table (by omega) hp]
      simpa using h
    · have back : 30 ≤ n-6 := by omega
      have eqn : n-6+6=n := by omega
      have res : (n-6)%6≠0 := by
        intro h
        apply residue
        rw [← eqn]
        simpa using h
      have shift := periodic_joint back hp
      rw [eqn] at shift
      rw [← shift]
      exact ih (n-6) (by omega) back res p hp

end PentominoShallow

#print axioms PentominoShallow.all_nonzero
