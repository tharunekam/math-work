import PrimePathCyclotomic

/-! At X=4 the one-edge path 7,13 attains the third cyclotomic ratio.
To bound longer paths, the only prefix requiring examination beyond 13
is 7,13,103. The bounds allow every even edge multiplier. -/
namespace PrimePathFour

open BranchPathGain BranchPathTail BranchMultiplierInterval PrimePathBarrier PrimePathCyclotomic

private theorem start_admissible {p : Nat} {ss : List Step}
    (h : AllVertices NoProperDivisor p ss) : NoProperDivisor p := by
  cases ss with
  | nil => exact h
  | cons s ss => exact h.1

private theorem successor_form (s : Step) (p : Nat) :
    ∃ m : Nat, 0 < m ∧ next s p = 2 * m * p - 1 := by
  refine ⟨2 ^ s.jump * (s.sideExcess + 1), Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _), ?_⟩
  simp only [next, multiplier, Nat.pow_succ]
  rw [show 2 ^ s.jump * 2 * (s.sideExcess + 1) = 2 * (2 ^ s.jump * (s.sideExcess + 1)) by ac_rfl]

private theorem exclude {p a : Nat} (h : NoProperDivisor p) (d : Nat) (h₁ : 1 < d)
    (h₂ : d < a) (h₃ : d ∣ a) : p ≠ a := by
  rintro rfl; exact h d h₁ h₂ h₃

private theorem from_thirteen (s : Step) (h : NoProperDivisor (next s 13)) :
    next s 13 = 103 ∨ 155 ≤ next s 13 := by
  have h25 := exclude (a := 25) h 5 (by decide) (by decide) (by decide)
  have h51 := exclude (a := 51) h 3 (by decide) (by decide) (by decide)
  have h77 := exclude (a := 77) h 7 (by decide) (by decide) (by decide)
  have h129 := exclude (a := 129) h 3 (by decide) (by decide) (by decide)
  obtain ⟨m, hm, he⟩ := successor_form s 13
  omega

private theorem from_103 (s : Step) (h : NoProperDivisor (next s 103)) : 617 ≤ next s 103 := by
  have h205 := exclude (a := 205) h 5 (by decide) (by decide) (by decide)
  have h411 := exclude (a := 411) h 3 (by decide) (by decide) (by decide)
  obtain ⟨m, hm, he⟩ := successor_form s 103
  omega

private theorem tail_cutoff (ss : List Step) {p A B : Nat} (hp : 1 < p) (ha : 0 < A)
    (hc : (p + 1) * A ≤ (p - 1) * B) :
    eulerNumerator p ss * A < eulerDenominator p ss * B := by
  have h := euler_product_strict ss hp
  apply Nat.lt_of_mul_lt_mul_right (a := p - 1)
  calc
    _ = (eulerNumerator p ss * (p - 1)) * A := by ac_rfl
    _ < (eulerDenominator p ss * (p + 1)) * A := Nat.mul_lt_mul_of_pos_right h ha
    _ = eulerDenominator p ss * ((p + 1) * A) := Nat.mul_assoc _ _ _
    _ ≤ eulerDenominator p ss * ((p - 1) * B) := Nat.mul_le_mul_left _ hc
    _ = _ := by ac_rfl

private theorem skip_thirteen (s : Step) (ss : List Step) (hs : next s 7 ≠ 13) :
    eulerNumerator 7 (s :: ss) * 13 < eulerDenominator 7 (s :: ss) * 16 := by
  obtain ⟨m, hm, he⟩ := successor_form s 7
  have bound : 27 ≤ next s 7 := by omega
  have cut := tail_cutoff ss (p := next s 7) (A := 104) (B := 112) (by omega) (by decide) (by omega)
  change (8 * eulerNumerator (next s 7) ss) * 13 < (7 * eulerDenominator (next s 7) ss) * 16
  omega

/-- For X=4 every admissible path has ratio strictly below W(4,5)=256/205. -/
theorem below_fifth (ss : List Step) (hall : AllVertices NoProperDivisor 7 ss) :
    eulerNumerator 7 ss * 205 < eulerDenominator 7 ss * 256 := by
  cases ss with
  | nil => decide
  | cons s ss =>
    by_cases h13 : next s 7 = 13
    · have ha : AllVertices NoProperDivisor 13 ss := h13 ▸ hall.2
      simp only [eulerNumerator, eulerDenominator, h13]
      cases ss with
      | nil => decide
      | cons t ts =>
        have ht := from_thirteen t (start_admissible ha.2)
        simp only [eulerNumerator, eulerDenominator]
        rcases ht with h103 | hlarge
        · rw [h103]
          have hb : AllVertices NoProperDivisor 103 ts := h103 ▸ ha.2
          cases ts with
          | nil => decide
          | cons u us =>
            have hu := from_103 u (start_admissible hb.2)
            have cut := tail_cutoff us (p := next u 103) (A := 8 * 14 * 104 * 205)
              (B := 7 * 13 * 103 * 256) (by omega) (by decide) (by omega)
            simp only [eulerNumerator, eulerDenominator]
            omega
        · have cut := tail_cutoff ts (p := next t 13) (A := 8 * 14 * 205)
            (B := 7 * 13 * 256) (by omega) (by decide) (by omega)
          omega
    · have cut := skip_thirteen s ss h13
      omega

private theorem den_lt_num (p : Nat) (ss : List Step) :
    eulerDenominator p ss < eulerNumerator p ss := by
  induction ss generalizing p with
  | nil => exact Nat.lt_succ_self _
  | cons s ss ih =>
    change p * eulerDenominator (next s p) ss < (p+1) * eulerNumerator (next s p) ss
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ p))
      (Nat.mul_lt_mul_of_pos_left (ih (next s p)) (Nat.succ_pos _))

/-- Even without a primality assumption, the ratio W(4,3)=16/13 is
attained precisely by paths with the vertex list 7,13. -/
theorem at_third_iff (ss : List Step) :
    eulerNumerator 7 ss * 13 = eulerDenominator 7 ss * 16 ↔
      ∃ s : Step, ss = [s] ∧ next s 7 = 13 := by
  constructor
  · intro h
    cases ss with
    | nil => contradiction
    | cons s ss =>
      by_cases h13 : next s 7 = 13
      · cases ss with
        | nil => exact ⟨s, rfl, h13⟩
        | cons t ts =>
          simp only [eulerNumerator, eulerDenominator, h13] at h
          have strict := den_lt_num (next t 13) ts
          omega
      · have strict := skip_thirteen s ss h13
        omega
  · rintro ⟨s,rfl,h13⟩
    simp [eulerNumerator, eulerDenominator, h13]

/-- Both vertices of the explicit realization have no proper divisor. -/
theorem third_witness :
    AllVertices NoProperDivisor 7 [⟨0,0⟩] ∧
      eulerNumerator 7 [⟨0,0⟩] * 13 = eulerDenominator 7 [⟨0,0⟩] * 16 := by
  have prime7 : NoProperDivisor 7 := fun d lo hi =>
    (by decide : ∀ i : Fin 7, 1 < i.val → ¬ i.val ∣ 7) ⟨d,hi⟩ lo
  have prime13 : NoProperDivisor 13 := fun d lo hi =>
    (by decide : ∀ i : Fin 13, 1 < i.val → ¬ i.val ∣ 13) ⟨d,hi⟩ lo
  exact ⟨⟨prime7,prime13⟩, by decide⟩

end PrimePathFour
