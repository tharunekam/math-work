import Mathlib

/-! # Counts of Sidon marks modulo three

The finite-count identity holds for all finite sets of integer marks.
The specialization takes the antipodal double/hole count at the near-diameter
modulus as an explicit hypothesis. The final consequence uses the inert prime two.
-/

namespace W65.EisensteinCounts

/-- The positive definite norm of an Eisenstein integer in the basis $1,\omega$. -/
def normForm (u v : ℤ) : ℤ := u ^ 2 - u * v + v ^ 2

private def hit (a r : ZMod 3) : ℤ := if a = r then 1 else 0

/-- Number of marks in one residue class, regarded as an integer. -/
def residueCount (A : Finset ℤ) (r : ZMod 3) : ℤ := ∑ a ∈ A, hit (a : ZMod 3) r

/-- Ordered pairs of different marks in the same residue class. The subtracted
cardinality removes the diagonal pairs $(a,a)$, each counted exactly once. -/
def sameOffDiagonal (A : Finset ℤ) : ℤ :=
  (∑ a ∈ A, ∑ b ∈ A, hit (a : ZMod 3) (b : ZMod 3)) - (A.card : ℤ)

private theorem hits_sum (a : ZMod 3) : hit a 0 + hit a 1 + hit a 2 = 1 := by
  exact (by decide : ∀ a : ZMod 3, hit a 0 + hit a 1 + hit a 2 = 1) a

private theorem hits_pair (a b : ZMod 3) :
    hit a b = hit a 0 * hit b 0 + hit a 1 * hit b 1 + hit a 2 * hit b 2 := by
  exact (by decide : ∀ a b : ZMod 3,
    hit a b = hit a 0 * hit b 0 + hit a 1 * hit b 1 + hit a 2 * hit b 2) a b

/-- The three residue counts sum to the true cardinality. -/
theorem residueCount_sum (A : Finset ℤ) :
    residueCount A 0 + residueCount A 1 + residueCount A 2 = (A.card : ℤ) := by
  unfold residueCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [hits_sum]
  simp

private theorem pair_sum (A : Finset ℤ) (r : ZMod 3) :
    (∑ a ∈ A, ∑ b ∈ A, hit (a : ZMod 3) r * hit (b : ZMod 3) r) =
      residueCount A r ^ 2 := by
  unfold residueCount
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  exact (Finset.mul_sum ..).symm

/-- The equal-residue directed pair count is the sum of squared fiber sizes
with the diagonal removed. -/
theorem sameOffDiagonal_eq (A : Finset ℤ) :
    sameOffDiagonal A = residueCount A 0 ^ 2 + residueCount A 1 ^ 2 +
      residueCount A 2 ^ 2 - (A.card : ℤ) := by
  unfold sameOffDiagonal
  congr 1
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A,
          (hit (a : ZMod 3) 0 * hit (b : ZMod 3) 0 +
           hit (a : ZMod 3) 1 * hit (b : ZMod 3) 1 +
           hit (a : ZMod 3) 2 * hit (b : ZMod 3) 2) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact hits_pair _ _
    _ = _ := by simp only [Finset.sum_add_distrib, pair_sum]

/-- Exact relation between the directed pair count and the Eisenstein norm.
This theorem needs no Sidon assumption. -/
theorem sameOffDiagonal_norm (A : Finset ℤ) :
    3 * sameOffDiagonal A =
      2 * normForm (residueCount A 0 - residueCount A 2)
        (residueCount A 1 - residueCount A 2) +
      (A.card : ℤ) ^ 2 - 3 * (A.card : ℤ) := by
  rw [sameOffDiagonal_eq, ← residueCount_sum A]
  unfold normForm
  ring

/-- At the modulus $K(K-1)+1=3B$, the baseline has $B-1$ nonzero multiples
of three. Each doubled or missing antipodal class divisible by three changes
the directed count by two. Under that count the defect is an Eisenstein norm. -/
theorem norm_eq_defect (A : Finset ℤ) (B doubles holes : ℤ)
    (hB : 3 * B = (A.card : ℤ) * ((A.card : ℤ) - 1) + 1)
    (hcount : sameOffDiagonal A = B - 1 + 2 * (doubles - holes)) :
    normForm (residueCount A 0 - residueCount A 2)
      (residueCount A 1 - residueCount A 2) =
      (A.card : ℤ) - 1 + 3 * (doubles - holes) := by
  have h := sameOffDiagonal_norm A
  rw [hcount] at h
  nlinarith only [h, hB]

/-- An even Eisenstein norm is divisible by four. -/
theorem four_dvd_norm_of_two_dvd (u v : ℤ) (heven : 2 ∣ normForm u v) :
    4 ∣ normForm u v := by
  obtain ⟨z, hz⟩ := heven
  obtain ⟨i, hi⟩ : ∃ i : ℤ, u = 2 * i ∨ u = 2 * i + 1 := ⟨u / 2, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℤ, v = 2 * j ∨ v = 2 * j + 1 := ⟨v / 2, by omega⟩
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · refine ⟨normForm i j, ?_⟩
    unfold normForm
    ring
  · have h : normForm (2*i) (2*j+1) =
        2*(2*i^2-2*i*j-i+2*j^2+2*j)+1 := by unfold normForm; ring
    omega
  · have h : normForm (2*i+1) (2*j) =
        2*(2*i^2+2*i-2*i*j-j+2*j^2)+1 := by unfold normForm; ring
    omega
  · have h : normForm (2*i+1) (2*j+1) =
        2*(2*i^2+i-2*i*j+j+2*j^2)+1 := by unfold normForm; ring
    omega

/-- The adjusted baseline cannot be two modulo four. -/
theorem defect_not_two_mod_four (A : Finset ℤ) (B doubles holes : ℤ)
    (hB : 3 * B = (A.card : ℤ) * ((A.card : ℤ) - 1) + 1)
    (hcount : sameOffDiagonal A = B - 1 + 2 * (doubles - holes)) :
    ((A.card : ℤ) - 1 + 3 * (doubles - holes)) % 4 ≠ 2 := by
  rw [← norm_eq_defect A B doubles holes hB hcount]
  intro h
  have heven : 2 ∣ normForm (residueCount A 0 - residueCount A 2)
      (residueCount A 1 - residueCount A 2) := by omega
  obtain ⟨z, hz⟩ := four_dvd_norm_of_two_dvd _ _ heven
  omega

#print axioms W65.EisensteinCounts.sameOffDiagonal_norm
#print axioms W65.EisensteinCounts.norm_eq_defect
#print axioms W65.EisensteinCounts.four_dvd_norm_of_two_dvd
#print axioms W65.EisensteinCounts.defect_not_two_mod_four

end W65.EisensteinCounts
