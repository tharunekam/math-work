import PrimePathEvenEndpoint

/-! Uniqueness of the two even-exponent supplier paths admitted at scale two.
The full multiplier word determines the ordered vertices, including the start. -/
namespace PrimePathEvenWords

open BranchPathGain BranchMultiplierInterval PrimePathBarrier PrimePathCyclotomic
open PrimePathTerminalReconstruction PrimePathWordUnique

private theorem terminal_good {p : Nat} {xs : List Step}
    (h : AllVertices NoProperDivisor p xs) : NoProperDivisor (endpoint p xs) := by
  induction xs generalizing p with
  | nil => exact h
  | cons s ss ih => exact ih h.2

private theorem last_data (pre : List Step) (s : Step) {p : Nat} (hp : 0 < p)
    (h : AllVertices NoProperDivisor p (pre ++ [s])) :
    NoProperDivisor (endpoint p pre) ∧
    endpoint p (pre ++ [s]) + 1 = factor s * endpoint p pre ∧
    total (pre ++ [s]) = factor s * total pre := by
  induction pre generalizing p with
  | nil =>
    have pos := Nat.mul_pos (show 0 < factor s by have := two_le_factor s; omega) hp
    refine ⟨h.1, ?_, ?_⟩
    · change factor s * p - 1 + 1 = factor s * p
      omega
    · simp [total]
  | cons t ts ih =>
    have hp' : 0 < next t p := PrimePathTerminalBalance.endpoint_positive [t] hp
    obtain ⟨good, terminal, scale⟩ := ih hp' h.2
    refine ⟨good, terminal, ?_⟩
    change total (ts ++ [s]) * factor t = factor s * (total ts * factor t)
    rw [scale, Nat.mul_assoc]

private theorem two_or_six (s : Step) (d : factor s ∣ 6) :
    factor s = 2 ∨ factor s = 6 := by
  have bound := Nat.le_of_dvd (by decide : 0 < 6) d
  have low := two_le_factor s
  have ev : factor s = 2*(2^s.jump*(s.sideExcess+1)) := by
    simp only [factor, multiplier, Nat.pow_succ]
    ac_rfl
  have four : factor s ≠ 4 := by
    intro eqn
    rw [eqn] at d
    exact (by decide : ¬ (4 ∣ 6)) d
  omega

private theorem compare_prefix {ss : List Step} (ref : List Step) {E T k : Nat}
    (good : AllVertices NoProperDivisor 3 ss) (he : endpoint 3 ss = E)
    (ht : total ss = T) (nontrivial : 3 ≠ E) (gcdSix : Nat.gcd (E+1) T = 6)
    (bad : ¬ NoProperDivisor ((E+1)/2))
    (refEnd : 6*endpoint 3 ref = E+1) (refTotal : 6*total ref = T)
    (binary : total ref ∣ 2^k) :
    ss.map factor = (ref ++ [(⟨0,2⟩ : Step)]).map factor ∧
    vertices 3 ss = vertices 3 (ref ++ [(⟨0,2⟩ : Step)]) := by
  have ne : ss ≠ [] := by
    rintro rfl
    exact nontrivial he
  obtain ⟨pre, s, rfl⟩ : ∃ (pre : List Step) (s : Step), ss = pre ++ [s] :=
    ⟨ss.dropLast, ss.getLast ne, (List.dropLast_concat_getLast ne).symm⟩
  obtain ⟨prime, last, scale⟩ := last_data pre s (by decide : 0<3) good
  rw [he] at last
  rw [ht] at scale
  have divides : factor s ∣ Nat.gcd (E+1) T :=
    Nat.dvd_gcd ⟨endpoint 3 pre,last⟩ ⟨total pre,scale⟩
  rw [gcdSix] at divides
  have lastFactor : factor s = 6 := by
    rcases two_or_six s divides with two | six
    · rw [two] at last
      have eqn : endpoint 3 pre = (E+1)/2 := by omega
      exact False.elim (bad (eqn ▸ prime))
    · exact six
  rw [lastFactor] at last scale
  have sameEnd : endpoint 3 pre = endpoint 3 ref := by omega
  have sameTotal : total pre = total ref := by omega
  have pword := PrimePathBinaryFactors.binary_factors (ss := pre) (sameTotal ▸ binary)
  have rword := PrimePathBinaryFactors.binary_factors binary
  have w := word_unique (by decide : 2 ≤ 3) pword rword sameEnd
  have ws : (pre ++ [s]).map factor = (ref ++ [(⟨0,2⟩ : Step)]).map factor := by
    simp only [List.map_append, List.map_cons, List.map_nil, w, lastFactor]
    rfl
  exact ⟨ws, vertices_of_word_eq _ ws⟩

/-- Every admissible scale-two path realizing exponent four has one edge of factor six. -/
theorem four (ss : List Step) (good : AllVertices NoProperDivisor 3 ss)
    (identity : Matches 2 4 ss) :
    ss.map factor = [6] ∧ vertices 3 ss = [3,17] := by
  obtain ⟨he,ht⟩ := (PrimePathEvenEndpoint.realizes_iff (by decide : 0<1)
    (by decide : 2≤4) (by decide) ss (terminal_good good)).mp identity
  change endpoint 3 ss = 17 at he
  change 2*total ss = 12 at ht
  exact compare_prefix (k:=0) (T:=6) [] good he (by omega) (by decide) (by decide)
    (fun h => h 3 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)

/-- Every admissible scale-two path realizing exponent eight has edge factors 4, 4, 6. -/
theorem eight (ss : List Step) (good : AllVertices NoProperDivisor 3 ss)
    (identity : Matches 2 8 ss) :
    ss.map factor = [4,4,6] ∧ vertices 3 ss = [3,11,43,257] := by
  obtain ⟨he,ht⟩ := (PrimePathEvenEndpoint.realizes_iff (by decide : 0<1)
    (by decide : 2≤8) (by decide) ss (terminal_good good)).mp identity
  change endpoint 3 ss = 257 at he
  change 2*total ss = 192 at ht
  exact compare_prefix (k:=4) (T:=96) [⟨1,0⟩,⟨1,0⟩] good he (by omega)
    (by decide) (by decide) (fun h => h 3 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)

end PrimePathEvenWords
