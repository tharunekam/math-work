import SquareCharges
import BranchTables

namespace PentominoSigned

def oddLines (S : Finset (ℕ × ℕ)) (idx : ℕ × ℕ → ℕ) : ℕ :=
  (S.filter (fun p => idx p % 2 = 1)).card

def phase (n : ℕ) : ℕ := n % 2 * (n % 3)

theorem phase_le_two (n : ℕ) : phase n ≤ 2 := by
  have parity : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases parity with hp | hp <;> simp [phase, hp] <;> omega

private theorem signed_parity (S : Finset (ℕ × ℕ)) (idx : ℕ × ℕ → ℕ) :
    (∑ p ∈ S, paritySign (idx p)) = (S.card : ℤ) - 2 * (oddLines S idx : ℤ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [oddLines]
  | @insert p S hp ih =>
    rw [Finset.sum_insert hp, ih]
    by_cases odd : idx p % 2 = 1
    · have even : ¬ idx p % 2 = 0 := by omega
      simp [oddLines, Finset.filter_insert, odd, even, paritySign, hp] <;> ring
    · have even : idx p % 2 = 0 := by omega
      simp [oddLines, Finset.filter_insert, odd, even, paritySign, hp] <;> ring

private theorem point_row (p : ℕ × ℕ) :
    rowWeight 0 p + rowWeight 1 p + rowWeight 2 p = paritySign p.2 := by
  have classes : p.1 % 3 = 0 ∨ p.1 % 3 = 1 ∨ p.1 % 3 = 2 := by omega
  rcases classes with h | h | h <;> norm_num [rowWeight, h]

private theorem three_weights (S : Finset (ℕ × ℕ)) (w : Fin 3 → (ℕ × ℕ) → ℤ)
    (idx : (ℕ × ℕ) → ℕ)
    (point : ∀ p, w 0 p + w 1 p + w 2 p = paritySign (idx p)) :
    weight (w 0) S + weight (w 1) S + weight (w 2) S =
      (S.card : ℤ) - 2 * (oddLines S idx : ℤ) := by
  calc
    _ = ∑ p ∈ S, (w 0 p + w 1 p + w 2 p) := by simp [weight, Finset.sum_add_distrib]
    _ = ∑ p ∈ S, paritySign (idx p) := Finset.sum_congr rfl (fun p _ => point p)
    _ = _ := signed_parity S idx

private theorem excess_sum (n : ℕ) : excess n 0 + excess n 1 + excess n 2 = (phase n : ℤ) := by
  have classes : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have parity : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases classes with h | h | h <;> rcases parity with e | e <;> norm_num [excess, phase, h, e]

/-- Both physical axes obey the congruence. The ten- and eleven-hole lookup
tables specialize it to the exact finite lists of allowable odd-line counts. -/
theorem physical_odd_lines {n : ℕ} {F : Finset (Finset (ℕ × ℕ))}
    (pack : OMA.S_oeis_a214294.IsPacking n F) :
    let H := packingHoles n F
    admissible H.card (phase n) (oddLines H Prod.snd) ∧
    admissible H.card (phase n) (oddLines H Prod.fst) := by
  let H := packingHoles n F
  change admissible H.card (phase n) (oddLines H Prod.snd) ∧
    admissible H.card (phase n) (oddLines H Prod.fst)
  obtain ⟨kr,kc,profile⟩ := hole_profiles pack
  obtain ⟨r₀,c₀⟩ := profile 0
  obtain ⟨r₁,c₁⟩ := profile 1
  obtain ⟨r₂,c₂⟩ := profile 2
  have row := three_weights H rowWeight Prod.snd point_row
  have col := three_weights H colWeight Prod.fst (fun p => point_row p.swap)
  have excesses := excess_sum n
  change weight (rowWeight 0) H = _ at r₀
  change weight (rowWeight 1) H = _ at r₁
  change weight (rowWeight 2) H = _ at r₂
  change weight (colWeight 0) H = _ at c₀
  change weight (colWeight 1) H = _ at c₁
  change weight (colWeight 2) H = _ at c₂
  have bound (idx : ℕ × ℕ → ℕ) : oddLines H idx ≤ H.card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  exact ⟨odd_lines (k := kr) (bound Prod.snd) (by omega),
    odd_lines (k := kc) (bound Prod.fst) (by omega)⟩

#print axioms physical_odd_lines
end PentominoSigned
