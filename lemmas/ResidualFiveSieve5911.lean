import ResidualFiveEnum5911
import ResidualFiveCancellation5911

/-! Completeness of the successor-divisibility search for lists whose successive
smallest factors have successors coprime to their remaining prime support. -/

namespace ResidualEffectiveBound

/-- For every suffix, the least entry's successor is coprime to every factor in the suffix. -/
def SuccessorCoprime5911 : List Nat → Prop
  | [] => True
  | p :: xs => (∀ q ∈ p :: xs, (p+1).Coprime q) ∧ SuccessorCoprime5911 xs

private theorem mem_successorHeads5911 {accept : Nat → Bool} {slots C B lower p : Nat}
    (floor : lower ≤ p) (ok : accept p = true) (divides : p+1 ∣ B)
    (lo : (C+(B-C)-1)/(B-C) ≤ p) (hi : p ≤ slots*B/(B-C)-1) :
    p ∈ successorHeads5911 accept slots C B lower := by
  have zero := Nat.mod_eq_zero_of_dvd divides
  simp only [successorHeads5911, List.mem_filter, List.mem_range'_1,
    Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨Nat.max_le.mpr ⟨floor, lo⟩, by omega⟩, ok, zero⟩

/-- Every sorted Euler-balance witness satisfying successor coprimality is included
in the finite search for the fixed left and right coefficients. -/
theorem mem_successorSearch5911_of_balance {accept : Nat → Bool}
    {spacing slots C B lower : Nat} {ps : List Nat} (pos : 0 < C)
    (hlen : ps.length ≤ slots) (allowed : ∀ p ∈ ps, lower ≤ p ∧ accept p = true)
    (ordered : ps.Pairwise (fun p q => p+spacing ≤ q)) (cop : SuccessorCoprime5911 ps)
    (bal : C * numerator ps = B * denominator ps) :
    ps ∈ successorSearch5911 accept spacing slots C B lower := by
  induction slots generalizing B lower ps with
  | zero =>
    exact (mem_fastFactorSearch_iff _ _ _ _ _ _ _ pos).mpr
      ((mem_factorSearch_iff _ _ _ _ _ _ _ pos).mpr ⟨hlen, allowed, ordered, bal⟩)
  | succ k ih =>
    cases k with
    | zero =>
      exact (mem_fastFactorSearch_iff _ _ _ _ _ _ _ pos).mpr
        ((mem_factorSearch_iff _ _ _ _ _ _ _ pos).mpr ⟨hlen, allowed, ordered, bal⟩)
    | succ k =>
      cases ps with
      | nil =>
        have eqn : C = B := by simpa [numerator, denominator] using bal
        simp [successorSearch5911, eqn]
      | cons p xs =>
        obtain ⟨headOrder, tailOrder⟩ := List.pairwise_cons.mp ordered
        have least : ∀ q ∈ p :: xs, p ≤ q := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | mem
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_add_right p spacing) (headOrder q mem)
        have mem : p ∈ p::xs := List.mem_cons_self
        have lt : C < B := by
          apply Nat.lt_of_not_ge
          intro h
          have bound := (least_factor_interval mem least bal).1
          rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul] at bound
          omega
        obtain ⟨lo, hi⟩ := least_factor_division_interval (by omega) mem least bal
        have cap := Nat.div_le_div_right (Nat.mul_le_mul_right B hlen) (c := B-C)
        obtain ⟨divides, balance⟩ := residual_successor_cancellation cop.1 bal
        obtain ⟨floor, ok⟩ := allowed p mem
        have hh : p ∈ successorHeads5911 accept (k+2) C B lower :=
          mem_successorHeads5911 floor ok divides lo (Nat.le_trans hi (Nat.sub_le_sub_right cap 1))
        have tt : xs ∈ successorSearch5911 accept spacing (k+1) C (B/(p+1)*p) (p+spacing) :=
          ih (by simpa using Nat.le_of_succ_le_succ hlen)
            (fun q hq => ⟨headOrder q hq, (allowed q (List.mem_cons_of_mem _ hq)).2⟩)
            tailOrder cop.2 balance
        rw [successorSearch5911, if_pos lt]
        exact List.mem_flatMap.mpr ⟨p, hh, List.mem_map.mpr ⟨xs, tt, rfl⟩⟩

end ResidualEffectiveBound
