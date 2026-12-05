import CanonicalEndpoints

/-!
# A mod-three condition forcing a four-site increase at one new prime

The endpoints of a maximal old interval survive its classes at two and three.
Its parity class covers two of any four positions added at either end. The
mod-three restriction then covers a third position on at least one side unless
the old maximal width is divisible by three.
-/

namespace WheelBoundary

private theorem four_right {x z q N : ℕ} {a : ℕ → ℕ} (hx : 3 ≤ x)
    (xq : x < q) (qz : q ≤ z) (prime : q.Prime) (old : CoversWith a x N)
    (oddN : N % 2 = 1) (a2 : a 2 % 2 = 1) (a3 : N % 3 = a 3 % 3) :
    Green46.IsCoveredByResidues z (N+4) := by
  let b (p : ℕ) := if p = q then N+1 else a p
  have keep {p : ℕ} (px : p ≤ x) : b p = a p := by
    have ne : p ≠ q := by omega
    simp only [b,if_neg ne]
  refine ⟨b,?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  by_cases inside : n ≤ N
  · obtain ⟨p,px,hp,hit⟩ := old n (Finset.mem_Icc.mpr ⟨lo,inside⟩)
    exact ⟨p,by omega,hp,by simpa only [keep px] using hit⟩
  · by_cases first : n=N+1
    · exact ⟨q,qz,prime,by simp [first,b,Nat.ModEq]⟩
    · by_cases third : n=N+3
      · refine ⟨3,by omega,Nat.prime_three,?_⟩
        rw [keep hx]
        change n%3=a 3%3
        omega
      · refine ⟨2,by omega,Nat.prime_two,?_⟩
        rw [keep (by omega : 2 ≤ x)]
        change n%2=a 2%2
        omega

private theorem four_left {x z q N : ℕ} {a : ℕ → ℕ} (hx : 3 ≤ x)
    (xq : x < q) (qz : q ≤ z) (prime : q.Prime) (old : CoversWith a x N)
    (a2 : a 2 % 2 = 1) (a3 : a 3 % 3 = 1) :
    Green46.IsCoveredByResidues z (N+4) := by
  let b (p : ℕ) := if p=q then 4 else a p+4
  have keep {p : ℕ} (px : p ≤ x) : b p=a p+4 := by
    have ne : p ≠ q := by omega
    simp only [b,if_neg ne]
  refine ⟨b,?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  by_cases inside : 5 ≤ n
  · obtain ⟨p,px,hp,hit⟩ := old (n-4) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    have back : n-4+4=n := by omega
    exact ⟨p,by omega,hp,by simpa only [keep px,back] using hit.add_right 4⟩
  · by_cases fourth : n=4
    · exact ⟨q,qz,prime,by simp [fourth,b,Nat.ModEq]⟩
    · by_cases second : n=2
      · refine ⟨3,by omega,Nat.prime_three,?_⟩
        rw [keep hx]
        change n%3=(a 3+4)%3
        omega
      · refine ⟨2,by omega,Nat.prime_two,?_⟩
        rw [keep (by omega : 2 ≤ x)]
        change n%2=(a 2+4)%2
        omega

theorem canonical_four_of_three {x z q : ℕ} (hx : 3 ≤ x) (xq : x < q)
    (qz : q ≤ z) (prime : q.Prime) (phase : Erdos687.Y x % 3 ≠ 0) :
    Erdos687.Y x + 4 ≤ Erdos687.Y z := by
  obtain ⟨a,old⟩ := canonical_attainment x
  obtain ⟨a2,oddN⟩ := maximal_parities (by omega : 2 ≤ x) old
  obtain ⟨l,r⟩ := maximal_avoids_boundaries old hx Nat.prime_three
  change 0 % 3 ≠ a 3 % 3 at l
  change (Erdos687.Y x+1)%3 ≠ a 3%3 at r
  apply le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues z n})
    (show BddAbove _ from ⟨primorial z,fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩)
  by_cases left : a 3 % 3 = 1
  · exact four_left hx xq qz prime old a2 left
  · exact four_right hx xq qz prime old oddN a2 (by omega)

#print axioms canonical_four_of_three

end WheelBoundary
