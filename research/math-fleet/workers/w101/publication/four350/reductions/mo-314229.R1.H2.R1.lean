import OMAReductions.R_mo_314229_R1

/-!
Four explicit 350-square inventories give an N = 100 two-square construction
whenever one of their four 69-oblong complements packs a 470-square.
The first child records the four positive geometric certificates.
The second child asks for one complementary packing.
Author: @tharunekam.
-/

namespace OMA.R_mo_314229_R1_H2_R1
open OMA.S_mo_314229

private structure Packing (A : Finset ℕ) (s : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  r : ℕ → Bool
  bounds : ∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s
  sep : ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
    x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
    y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k
  area : (∑ k ∈ A, k * (k + 1)) = s * s

private theorem combine (A : Finset ℕ) (sub : A ⊆ Finset.Icc 1 100)
    (first : Packing A 350) (second : Packing (Finset.Icc 1 100 \ A) 470) :
    OMA.R_mo_314229_R1.H2 := by
  let f (k : ℕ) : Fin 2 := if k ∈ A then 0 else 1
  let t (i : Fin 2) : ℕ := if i = 0 then 174 else 234
  let x (k : ℕ) := if k ∈ A then first.x k else second.x k
  let y (k : ℕ) := if k ∈ A then first.y k else second.y k
  let r (k : ℕ) := if k ∈ A then first.r k else second.r k
  have g0 : (Finset.Icc 1 100).filter (fun k => f k = 0) = A := by
    ext k
    by_cases h : k ∈ A
    · simp [f, h, sub h]
    · simp [f, h]
  have g1 : (Finset.Icc 1 100).filter (fun k => f k = 1) = Finset.Icc 1 100 \ A := by
    ext k
    by_cases h : k ∈ A <;> simp [f, h]
  refine ⟨100, 0, f, t, x, y, r, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (∑ k ∈ (Finset.Icc 1 100).filter (fun k => f k = 0), k*(k+1)) = _
      rw [g0]
      exact first.area
    · change (∑ k ∈ (Finset.Icc 1 100).filter (fun k => f k = 1), k*(k+1)) = _
      rw [g1]
      exact second.area
  · intro k hk
    by_cases h : k ∈ A
    · simpa [x, y, r, t, f, h] using first.bounds k h
    · simpa [x, y, r, t, f, h] using second.bounds k (Finset.mem_sdiff.mpr ⟨hk, h⟩)
  · intro k hk l hl different same
    by_cases ka : k ∈ A <;> by_cases la : l ∈ A
    · simpa [x, y, r, ka, la] using first.sep k ka l la different
    · simp [f, ka, la] at same
    · simp [f, ka, la] at same
    · simpa [x, y, r, ka, la] using second.sep k (Finset.mem_sdiff.mpr ⟨hk, ka⟩)
        l (Finset.mem_sdiff.mpr ⟨hl, la⟩) different

private theorem finish (A B : Finset ℕ)
    (sub : A ⊆ Finset.Icc 1 100) (same : B = Finset.Icc 1 100 \ A)
    (areaA : (∑ k ∈ A, k * (k + 1)) = 350 * 350)
    (areaB : (∑ k ∈ B, k * (k + 1)) = 470 * 470)
    (first : ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ A, x k + wd k (r k) ≤ 350 ∧ y k + ht k (r k) ≤ 350) ∧
      (∀ k ∈ A, ∀ l ∈ A, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k))
    (second : ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ B, x k + wd k (r k) ≤ 470 ∧ y k + ht k (r k) ≤ 470) ∧
      (∀ k ∈ B, ∀ l ∈ B, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)) :
    OMA.R_mo_314229_R1.H2 := by
  obtain ⟨xA, yA, rA, boundA, sepA⟩ := first
  obtain ⟨xB, yB, rB, boundB, sepB⟩ := second
  have secondPacking : Packing B 470 := ⟨xB, yB, rB, boundB, sepB, areaB⟩
  exact combine A sub ⟨xA, yA, rA, boundA, sepA, areaA⟩ (same ▸ secondPacking)

/-- All four stated inventories pack a 350-square. -/
def H1 : Prop :=
  ∀ A ∈ ({{6, 7, 11, 12, 13, 18, 23, 26, 30, 31, 39, 41, 45, 46, 50, 61, 62, 65, 66, 73, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98},
    {6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 41, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 85, 86, 88, 89, 93, 96, 97, 98},
    {6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98},
    {6, 7, 11, 12, 13, 19, 24, 27, 30, 31, 38, 42, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98}} : Finset (Finset ℕ)),
    ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ A, x k + wd k (r k) ≤ 350 ∧ y k + ht k (r k) ≤ 350) ∧
      (∀ k ∈ A, ∀ l ∈ A, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)

/-- One of the four complementary inventories packs a 470-square. -/
def H2 : Prop :=
  ∃ A ∈ ({{1, 2, 3, 4, 5, 8, 9, 10, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 27, 28, 29, 32, 33, 34, 35, 36, 37, 38, 40, 42, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 82, 83, 85, 87, 90, 91, 92, 94, 95, 99, 100},
    {1, 2, 3, 4, 5, 8, 9, 10, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37, 39, 40, 42, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 82, 83, 84, 87, 90, 91, 92, 94, 95, 99, 100},
    {1, 2, 3, 4, 5, 8, 9, 10, 14, 15, 16, 17, 19, 20, 21, 22, 24, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 82, 83, 85, 87, 90, 91, 92, 94, 95, 99, 100},
    {1, 2, 3, 4, 5, 8, 9, 10, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 28, 29, 32, 33, 34, 35, 36, 37, 39, 40, 41, 43, 44, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 82, 83, 85, 87, 90, 91, 92, 94, 95, 99, 100}} : Finset (Finset ℕ)),
    ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ A, x k + wd k (r k) ≤ 470 ∧ y k + ht k (r k) ≤ 470) ∧
      (∀ k ∈ A, ∀ l ∈ A, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)

section
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_mo_314229_R1.H2 := by
  intro first second
  obtain ⟨A, member, packing⟩ := second
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact finish {6, 7, 11, 12, 13, 18, 23, 26, 30, 31, 39, 41, 45, 46, 50, 61, 62, 65, 66, 73, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98} _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (first _ (by decide +kernel)) packing
  · exact finish {6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 41, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 85, 86, 88, 89, 93, 96, 97, 98} _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (first _ (by decide +kernel)) packing
  · exact finish {6, 7, 11, 12, 13, 18, 23, 27, 30, 31, 38, 43, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98} _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (first _ (by decide +kernel)) packing
  · exact finish {6, 7, 11, 12, 13, 19, 24, 27, 30, 31, 38, 42, 45, 46, 50, 61, 62, 65, 66, 72, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98} _
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (first _ (by decide +kernel)) packing
end

end OMA.R_mo_314229_R1_H2_R1
