import CanonicalEndpoints

/-!
# Extending an extremal primorial cover by one fresh prime

A fresh prime and the existing parity class give two more consecutive covered
positions. When the distance between the old boundaries is divisible by the fresh
prime, the same new class works on both sides and gives four more positions.
-/

namespace WheelBoundary

private theorem lower_of_cover {x n : ℕ} (hc : Green46.IsCoveredByResidues x n) :
    n ≤ Erdos687.Y x := by
  change n ≤ sSup {a : ℕ | Green46.IsCoveredByResidues x a}
  exact le_csSup (s := {a : ℕ | Green46.IsCoveredByResidues x a})
    ⟨primorial x, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩ hc

/-- Reusable extension of any odd-width witness whose selected parity is odd. -/
theorem fresh_extend_two {x q z N : ℕ} {a : ℕ → ℕ} (hx : 2 ≤ x) (fresh : x < q)
    (allowed : q ≤ z) (prime : q.Prime) (width : N%2=1) (odd : a 2%2=1)
    (old : CoversWith a x N) :
    ∃ b, b 2%2=1 ∧ CoversWith b z (N+2) := by
  let b (p : ℕ) := if p=q then N+1 else a p
  have keep {p : ℕ} (h : p ≤ x) : b p=a p := by
    have ne : p≠q := by omega
    simp [b,ne]
  refine ⟨b, by simpa only [keep hx] using odd, ?_⟩
  intro m hm
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
  by_cases inside : m ≤ N
  · obtain ⟨p,px,hp,hit⟩ := old m (Finset.mem_Icc.mpr ⟨lo,inside⟩)
    exact ⟨p,by omega,hp,by simpa only [keep px] using hit⟩
  · by_cases boundary : m=N+1
    · exact ⟨q,allowed,prime,by simp [boundary,b,Nat.ModEq]⟩
    · refine ⟨2,by omega,Nat.prime_two,?_⟩
      rw [keep hx]
      change m%2=a 2%2
      omega

/-- When q divides N+1, its new class covers both old boundaries after a shift by two. -/
theorem fresh_extend_four {x q z N : ℕ} {a : ℕ → ℕ} (hx : 2 ≤ x) (fresh : x < q)
    (allowed : q ≤ z) (prime : q.Prime) (width : N%2=1) (odd : a 2%2=1)
    (div : q ∣ N+1) (old : CoversWith a x N) :
    ∃ b, b 2%2=1 ∧ CoversWith b z (N+4) := by
  let b (p : ℕ) := if p=q then 2 else a p+2
  have keep {p : ℕ} (h : p ≤ x) : b p=a p+2 := by
    have ne : p≠q := by omega
    simp [b,ne]
  have b2 : b 2%2=1 := by rw [keep hx]; omega
  refine ⟨b,b2,?_⟩
  intro m hm
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hm
  by_cases inside : 3 ≤ m ∧ m ≤ N+2
  · obtain ⟨p,px,hp,hit⟩ := old (m-2) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    have e : m-2+2=m := by omega
    exact ⟨p,by omega,hp,by simpa only [keep px,e] using hit.add_right 2⟩
  · by_cases boundary : m=2 ∨ m=N+3
    · refine ⟨q,allowed,prime,?_⟩
      rcases boundary with h|h
      · simp [h,b,Nat.ModEq]
      · have zero : N+1 ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr div
        simpa only [h,b,if_pos rfl,Nat.zero_add,Nat.add_assoc] using zero.add_right 2
    · refine ⟨2,by omega,Nat.prime_two,?_⟩
      change m%2=b 2%2
      omega

theorem canonical_increase_two {x q z : ℕ} (hx : 2 ≤ x) (fresh : x < q)
    (allowed : q ≤ z) (prime : q.Prime) : Erdos687.Y x + 2 ≤ Erdos687.Y z := by
  obtain ⟨a,old⟩ := canonical_attainment x
  obtain ⟨ao,width⟩ := maximal_parities hx old
  obtain ⟨b,_,covered⟩ := fresh_extend_two hx fresh allowed prime width ao old
  exact lower_of_cover ⟨b,covered⟩

theorem canonical_increase_four {x q z : ℕ} (hx : 2 ≤ x) (fresh : x < q)
    (allowed : q ≤ z) (prime : q.Prime) (div : q ∣ Erdos687.Y x+1) :
    Erdos687.Y x + 4 ≤ Erdos687.Y z := by
  obtain ⟨a,old⟩ := canonical_attainment x
  obtain ⟨ao,width⟩ := maximal_parities hx old
  obtain ⟨b,_,covered⟩ := fresh_extend_four hx fresh allowed prime width ao div old
  exact lower_of_cover ⟨b,covered⟩

#print axioms fresh_extend_two
#print axioms fresh_extend_four
#print axioms canonical_increase_two
#print axioms canonical_increase_four

end WheelBoundary
