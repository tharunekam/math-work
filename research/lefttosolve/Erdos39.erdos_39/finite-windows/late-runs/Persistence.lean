module
prelude
public import Init.Omega
public import Init.Data.Nat.Lemmas
public import Init.Data.Int.Pow
public import Init.Data.List.Lemmas

public section
namespace DenseSidon.Persistence

def cost (v : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cost v n + v n

private theorem final_le_average (v : Nat → Nat) (decreasing : ∀ j, v (j+1) ≤ v j)
    (n : Nat) : n * v n ≤ cost v n := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    have h := Nat.mul_le_mul_left n (decreasing n)
    have h' := decreasing n
    simp only [Nat.succ_mul, cost]
    omega

/-- Any initial segment of decreasing weights has at least the average
weight of a longer segment. This is an integer comparison. -/
theorem prefix_average (v : Nat → Nat) (decreasing : ∀ j, v (j+1) ≤ v j)
    {a b : Nat} (le : a ≤ b) : a * cost v b ≤ b * cost v a := by
  induction b with
  | zero => have ha : a = 0 := by omega
            simp [ha]
  | succ b ih =>
    rcases Decidable.em (a = b + 1) with eq | neq
    · simp [eq]
    · have lo : a ≤ b := by omega
      have monotone : ∀ k, a ≤ k → v k ≤ v a := by
        intro k
        induction k with
        | zero => intro h; have : a = 0 := by omega
                  simp [this]
        | succ k hk =>
          intro h
          rcases Decidable.em (a = k+1) with e | ne
          · simp [e]
          · exact Nat.le_trans (decreasing k) (hk (by omega))
      have last := Nat.le_trans (Nat.mul_le_mul_left a (monotone b lo))
        (final_le_average v decreasing a)
      simpa only [cost, Nat.mul_add, Nat.succ_mul] using Nat.add_le_add (ih lo) last

/-- If each restart has gap no greater than D, the aggregate persistence
charge over all gaps pays at least the length times the D-step mean. -/
theorem bounded_gap_charge (v : Nat → Nat) (decreasing : ∀ j, v (j+1) ≤ v j)
    (D : Nat) (gaps : List Nat) (bounded : ∀ g ∈ gaps, g ≤ D) :
    gaps.sum * cost v D ≤ D * (gaps.map (cost v)).sum := by
  induction gaps with
  | nil => simp
  | cons g gs ih =>
    have one := prefix_average v decreasing (bounded g (by simp))
    have rest := ih (fun z hz => bounded z (List.mem_cons_of_mem g hz))
    simpa only [List.sum_cons, List.map_cons, Nat.add_mul, Nat.mul_add] using
      Nat.add_le_add one rest

/-- A strict energy deficit forces at least one genuine long gap. -/
theorem exists_long_gap (v : Nat → Nat) (decreasing : ∀ j, v (j+1) ≤ v j)
    (D : Nat) (gaps : List Nat)
    (deficit : D * (gaps.map (cost v)).sum < gaps.sum * cost v D) :
    ∃ g ∈ gaps, D < g := by
  induction gaps with
  | nil => simp at deficit
  | cons g gs ih =>
    rcases Decidable.em (D < g) with h | hn
    · exact ⟨g, by simp, h⟩
    · have one := prefix_average v decreasing (a := g) (b := D) (by omega)
      simp only [List.sum_cons, List.map_cons, Nat.mul_add, Nat.add_mul] at deficit
      have d : D * (gs.map (cost v)).sum < gs.sum * cost v D := by omega
      obtain ⟨j, hj, hjD⟩ := ih d
      exact ⟨j, List.mem_cons_of_mem g hj, hjD⟩

#print axioms prefix_average
#print axioms bounded_gap_charge
#print axioms exists_long_gap
end DenseSidon.Persistence
