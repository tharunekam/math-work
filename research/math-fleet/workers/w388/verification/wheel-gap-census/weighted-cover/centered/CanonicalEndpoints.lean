import FormalConjectures.ErdosProblems.«687»

/-!
# Boundary classes of maximal primorial covers

Extending either end by one rules out two residue choices for every prime.
The resulting restrictions on two and three hold for every extremal assignment.
-/

namespace WheelBoundary

abbrev CoversWith (a : ℕ → ℕ) (x N : ℕ) : Prop :=
  ∀ m ∈ Finset.Icc 1 N, ∃ p ≤ x, p.Prime ∧ m ≡ a p [MOD p]

private theorem bounded (x : ℕ) : BddAbove {n : ℕ | Green46.IsCoveredByResidues x n} :=
  ⟨primorial x, fun _ hn => (Erdos687.lt_primorial_of_isCoveredByResidues hn).le⟩

theorem canonical_attainment (x : ℕ) : Green46.IsCoveredByResidues x (Erdos687.Y x) := by
  apply Nat.sSup_mem (s := {n : ℕ | Green46.IsCoveredByResidues x n}) _ (bounded x)
  refine ⟨0, fun _ => 0, ?_⟩
  intro m hm
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
  omega

theorem no_larger (x : ℕ) : ¬ Green46.IsCoveredByResidues x (Erdos687.Y x + 1) := by
  intro h
  have bad := le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues x n}) (bounded x) h
  change Erdos687.Y x + 1 ≤ Erdos687.Y x at bad
  omega

/-- Hitting the left endpoint extends the interval after shifting all residue choices. -/
theorem extend_left {a : ℕ → ℕ} {x N p : ℕ} (old : CoversWith a x N)
    (px : p ≤ x) (prime : p.Prime) (at_zero : 0 ≡ a p [MOD p]) :
    Green46.IsCoveredByResidues x (N+1) := by
  refine ⟨fun q => a q+1, ?_⟩
  intro m hm
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
  by_cases first : m = 1
  · subst m
    exact ⟨p,px,prime,by simpa using at_zero.add_right 1⟩
  obtain ⟨q,qx,hq,hit⟩ := old (m-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have back : m-1+1=m := by omega
  exact ⟨q,qx,hq,by simpa only [back] using hit.add_right 1⟩

theorem extend_right {a : ℕ → ℕ} {x N p : ℕ} (old : CoversWith a x N)
    (px : p ≤ x) (prime : p.Prime) (at_right : N+1 ≡ a p [MOD p]) :
    Green46.IsCoveredByResidues x (N+1) := by
  refine ⟨a, ?_⟩
  intro m hm
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
  by_cases last : m = N+1
  · exact ⟨p,px,prime,by simpa only [last] using at_right⟩
  · exact old m (Finset.mem_Icc.mpr ⟨lo,by omega⟩)

theorem maximal_avoids_boundaries {a : ℕ → ℕ} {x p : ℕ}
    (cover : CoversWith a x (Erdos687.Y x)) (px : p ≤ x) (prime : p.Prime) :
    (¬ 0 ≡ a p [MOD p]) ∧ (¬ Erdos687.Y x + 1 ≡ a p [MOD p]) :=
  ⟨fun h => no_larger x (extend_left cover px prime h),
    fun h => no_larger x (extend_right cover px prime h)⟩

theorem maximal_parities {a : ℕ → ℕ} {x : ℕ} (hx : 2 ≤ x)
    (cover : CoversWith a x (Erdos687.Y x)) : a 2 % 2 = 1 ∧ Erdos687.Y x % 2 = 1 := by
  obtain ⟨l,r⟩ := maximal_avoids_boundaries cover hx Nat.prime_two
  change 0 % 2 ≠ a 2 % 2 at l
  change (Erdos687.Y x+1)%2 ≠ a 2%2 at r
  omega

theorem maximal_width_is_odd {x : ℕ} (hx : 2 ≤ x) : Erdos687.Y x % 2 = 1 := by
  obtain ⟨a,cover⟩ := canonical_attainment x
  exact (maximal_parities (a := a) hx cover).2

/-- At three the center is chosen exactly when it is nonzero modulo three. -/
theorem maximal_three_center_iff {a : ℕ → ℕ} {x : ℕ} (hx : 3 ≤ x)
    (cover : CoversWith a x (Erdos687.Y x)) :
    ((Erdos687.Y x+1)/2 ≡ a 3 [MOD 3]) ↔ (Erdos687.Y x+1)/2 % 3 ≠ 0 := by
  obtain ⟨l,r⟩ := maximal_avoids_boundaries cover hx Nat.prime_three
  change 0%3 ≠ a 3%3 at l
  change (Erdos687.Y x+1)%3 ≠ a 3%3 at r
  change (Erdos687.Y x+1)/2 % 3 = a 3%3 ↔ _
  let c := (Erdos687.Y x + 1) / 2
  change c % 3 = a 3 % 3 ↔ c % 3 ≠ 0
  have even := maximal_width_is_odd (by omega : 2 ≤ x)
  have twice : Erdos687.Y x + 1 = 2 * c := by dsimp [c]; omega
  have residues : (Erdos687.Y x + 1) % 3 = (2 * (c % 3)) % 3 := by
    calc
      (Erdos687.Y x + 1) % 3 = (2 * c) % 3 := congrArg (fun n : ℕ => n % 3) twice
      _ = (2 * (c % 3)) % 3 := Nat.mul_mod 2 c 3
  have cases : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
  rcases cases with h | h | h <;> rw [h] at residues ⊢ <;> norm_num at residues ⊢ <;> omega

/-- At the checked 73-sieve maximum, two and three use the center; five and nineteen avoid it. -/
theorem restrictions_at_189 {a : ℕ → ℕ} (eq : Erdos687.Y 73 = 189)
    (cover : CoversWith a 73 189) :
    95 ≡ a 2 [MOD 2] ∧ 95 ≡ a 3 [MOD 3] ∧
      (¬95 ≡ a 5 [MOD 5]) ∧ (¬95 ≡ a 19 [MOD 19]) := by
  have old : CoversWith a 73 (Erdos687.Y 73) := by simpa only [eq] using cover
  obtain ⟨_,r2⟩ := maximal_avoids_boundaries old (by decide : 2 ≤ 73) Nat.prime_two
  obtain ⟨l3,r3⟩ := maximal_avoids_boundaries old (by decide : 3 ≤ 73) Nat.prime_three
  have l5 := (maximal_avoids_boundaries old (by decide : 5 ≤ 73) (by decide : Nat.Prime 5)).1
  have l19 := (maximal_avoids_boundaries old (by decide : 19 ≤ 73) (by decide : Nat.Prime 19)).1
  rw [eq] at r2 r3
  simp only [Nat.ModEq] at r2 l3 r3 l5 l19 ⊢
  omega

#print axioms canonical_attainment
#print axioms no_larger
#print axioms maximal_avoids_boundaries
#print axioms maximal_width_is_odd
#print axioms maximal_three_center_iff
#print axioms restrictions_at_189

end WheelBoundary
