prelude
import Init.Data.Nat.Lcm
import Init.Data.List.Perm
import Init.Omega
import Init.RCases

namespace A154258.PeriodBound

/-- The common stride after preserving the listed positive periods. -/
def joint (stride : Nat) : List Nat → Nat
  | [] => stride
  | p :: ps => Nat.lcm (joint stride ps) p

/-- The bound for the joint normalized period is the product of the successive
fiber bounds, equivalently `b ^ k * k!`. -/
def growth (b : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (b * (k + 1)) * growth b k

/-- A modulus divisible by every positive number up to its argument. -/
def intervalLcm : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.lcm (intervalLcm k) (k + 1)

/-- The divisibility bound keeps all the possible stride multipliers at
each step. It is stronger than merely bounding the joint period in size. -/
def universal (b : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => intervalLcm (b * (k + 1)) * universal b k

theorem dvd_intervalLcm {p k : Nat} (hp : 0 < p) (h : p ≤ k) : p ∣ intervalLcm k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : p = k + 1
    · subst p
      exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem joint_dvd_iff (stride : Nat) (ps : List Nat) (m : Nat) :
    joint stride ps ∣ m ↔ stride ∣ m ∧ ∀ p ∈ ps, p ∣ m := by
  induction ps with
  | nil => simp [joint]
  | cons a as ih =>
    simp only [joint, Nat.lcm_dvd_iff, ih, List.mem_cons]
    constructor
    · rintro ⟨⟨hs, hrest⟩, ha⟩
      refine ⟨hs, ?_⟩
      intro p h
      rcases h with rfl | hm
      · exact ha
      · exact hrest _ hm
    · rintro ⟨hs, hh⟩
      exact ⟨⟨hs, fun p h => hh p (Or.inr h)⟩, hh a (Or.inl rfl)⟩

theorem joint_perm (stride : Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    joint stride xs = joint stride ys := by
  have same (m : Nat) : joint stride xs ∣ m ↔ joint stride ys ∣ m := by
    rw [joint_dvd_iff, joint_dvd_iff]
    exact ⟨fun ⟨hs, hx⟩ => ⟨hs, fun p hp => hx p (h.mem_iff.mpr hp)⟩,
           fun ⟨hs, hy⟩ => ⟨hs, fun p hp => hy p (h.mem_iff.mp hp)⟩⟩
  exact Nat.dvd_antisymm ((same _).mpr (Nat.dvd_refl _)) ((same _).mp (Nat.dvd_refl _))

/-- With any sublist preserved, at least one of the remaining periods has
a positive normalized length at most `b` times the number still remaining.
The admissible period may depend on which sublist was preserved. -/
def HasShortOrbit (b stride : Nat) (periods : List Nat) : Prop :=
  ∀ chosen todo : List Nat, (chosen ++ todo).Perm periods → todo ≠ [] →
    ∃ p ∈ todo, 0 < p / Nat.gcd (joint stride chosen) p ∧
               p / Nat.gcd (joint stride chosen) p ≤ b * todo.length

/-- For any number of exceptional periods satisfying the short-orbit condition,
their joint period is at most `stride * b^k * k!` and divides `stride` times
the product of the (k) interval lcms. Repeated periods are allowed. -/
theorem joint_bounds {b stride : Nat} {periods : List Nat} (h : HasShortOrbit b stride periods) :
    joint stride periods ≤ stride * growth b periods.length ∧
    joint stride periods ∣ stride * universal b periods.length := by
  have aux (n : Nat) : ∀ chosen todo : List Nat, todo.length = n →
      (chosen ++ todo).Perm periods →
      joint stride periods ≤ joint stride chosen * growth b n ∧
      joint stride periods ∣ joint stride chosen * universal b n := by
    induction n with
    | zero =>
      intro chosen todo ht hp
      have e : todo = [] := List.length_eq_zero_iff.mp ht
      subst todo
      have heq : joint stride chosen = joint stride periods := joint_perm stride (by simpa using hp)
      simp [growth, universal, heq]
    | succ n ih =>
      intro chosen todo ht hp
      have hn : todo ≠ [] := by
        intro e
        simp [e] at ht
      obtain ⟨p, hm, hpos, hs⟩ := h chosen todo hp hn
      let tail := todo.erase p
      have hperm : todo.Perm (p :: tail) := List.perm_cons_erase hm
      have hlen : tail.length = n := by
        have he := hperm.length_eq
        simp only [List.length_cons] at he
        omega
      have hp' : ((p :: chosen) ++ tail).Perm periods :=
        ((List.perm_middle (a := p) (l₁ := chosen) (l₂ := tail)).symm.trans
            (List.Perm.append_left chosen hperm.symm)).trans hp
      obtain ⟨bound, divis⟩ := ih (p :: chosen) tail hlen hp'
      let old := joint stride chosen
      let q := p / Nat.gcd old p
      have split : joint stride (p :: chosen) = old * q := Nat.mul_div_assoc old (Nat.gcd_dvd_right old p)
      have hq : q ≤ b * (n + 1) := by simpa [q, old, ht] using hs
      have dq : q ∣ intervalLcm (b * (n + 1)) := dvd_intervalLcm hpos hq
      rw [split] at bound divis
      constructor
      · calc
          joint stride periods ≤ old * q * growth b n := bound
          _ ≤ (old * (b * (n+1))) * growth b n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left old hq)
          _ = joint stride chosen * growth b (n+1) := Nat.mul_assoc _ _ _
      · apply Nat.dvd_trans divis
        simpa only [universal, ← Nat.mul_assoc] using
          Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left old dq) (universal b n)
  exact aux periods.length [] periods rfl (List.Perm.refl _)

theorem growth_factorial (b k : Nat) : growth b k = b ^ k * growth 1 k := by
  induction k with
  | zero => simp [growth]
  | succ k ih =>
    simp only [growth, ih, Nat.pow_succ, Nat.one_mul]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem four_two_fiber_constants : growth 2 4 = 384 ∧ universal 2 4 = 1209600 := by decide

theorem five_two_fiber_constants : growth 2 5 = 3840 ∧ universal 2 5 = 3048192000 := by decide

#print axioms joint_bounds
#print axioms growth_factorial
#print axioms four_two_fiber_constants
#print axioms five_two_fiber_constants

end A154258.PeriodBound
