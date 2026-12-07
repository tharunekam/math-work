import OMAReductions.R_mo_314229_R1

/-! The mixed domino contact layout in mixed-anchors-16.json (mask 44047f66)
packs fourteen oblongs in a 58-square. A packing of its twenty-five remaining
prefix labels into a 134-square suffices for the registered finite certificate. -/

namespace W101.MixedDomino39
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

private structure Entry where
  x : ℕ
  y : ℕ
  upright : Bool

private def bounded (row : ℕ → Entry) (k : ℕ) : Bool :=
  decide ((row k).x + wd k (row k).upright ≤ 58 ∧
    (row k).y + ht k (row k).upright ≤ 58)

private def separated (row : ℕ → Entry) (k l : ℕ) : Bool :=
  decide (k = l ∨ (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y)

private def ofRows (keys : List ℕ) (row : ℕ → Entry)
    (hb : keys.all (bounded row) = true)
    (hs : keys.all (fun k => keys.all (separated row k)) = true)
    (ha : (∑ k ∈ keys.toFinset, k * (k + 1)) = 58 * 58) :
    Packing keys.toFinset 58 where
  x := fun k => (row k).x
  y := fun k => (row k).y
  r := fun k => (row k).upright
  bounds := by
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp hb k (List.mem_toFinset.mp hk))
  sep := by
    intro k hk l hl hne
    have h := List.all_eq_true.mp hs k (List.mem_toFinset.mp hk)
    have v := List.all_eq_true.mp h l (List.mem_toFinset.mp hl)
    unfold separated at v
    exact (of_decide_eq_true v).resolve_left hne
  area := ha

private def keys : List ℕ := [2, 3, 6, 7, 9, 10, 11, 12, 13, 14, 15, 19, 27, 31]
def firstLabels : Finset ℕ := keys.toFinset
def remaining : Finset ℕ := {1, 4, 5, 8, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39}

private def row : ℕ → Entry
  | 2 => ⟨0, 7, true⟩
  | 3 => ⟨2, 7, false⟩
  | 6 => ⟨0, 0, true⟩
  | 7 => ⟨19, 23, true⟩
  | 9 => ⟨6, 0, true⟩
  | 10 => ⟨15, 0, false⟩
  | 11 => ⟨19, 31, true⟩
  | 12 => ⟨0, 10, true⟩
  | 13 => ⟨12, 10, false⟩
  | 14 => ⟨0, 43, true⟩
  | 15 => ⟨14, 43, false⟩
  | 19 => ⟨0, 23, true⟩
  | 27 => ⟨30, 31, false⟩
  | 31 => ⟨26, 0, false⟩
  | _ => ⟨0, 0, false⟩

private def known : Packing firstLabels 58 :=
  ofRows keys row (by decide +kernel) (by decide +kernel) (by decide +kernel)

def Fits (A : Finset ℕ) (s : ℕ) : Prop :=
  ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
    (∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s) ∧
    (∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)

theorem first_fits : Fits firstLabels 58 :=
  ⟨known.x, known.y, known.r, known.bounds, known.sep⟩

private lemma finish (A B : Finset ℕ)
    (sub : A ⊆ Finset.Icc 1 39) (same : B = Finset.Icc 1 39 \ A)
    (areaA : (∑ k ∈ A, k * (k + 1)) = 58 * 58)
    (areaB : (∑ k ∈ B, k * (k + 1)) = 134 * 134)
    (first : ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ A, x k + wd k (r k) ≤ 58 ∧ y k + ht k (r k) ≤ 58) ∧
      (∀ k ∈ A, ∀ l ∈ A, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k))
    (second : ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
      (∀ k ∈ B, x k + wd k (r k) ≤ 134 ∧ y k + ht k (r k) ≤ 134) ∧
      (∀ k ∈ B, ∀ l ∈ B, k ≠ l →
        x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
        y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)) :
    OMA.R_mo_314229_R1.H2 := by
  subst B
  obtain ⟨xA, yA, rA, boundA, sepA⟩ := first
  obtain ⟨xB, yB, rB, boundB, sepB⟩ := second
  let f (k : ℕ) : Fin 2 := if k ∈ A then 0 else 1
  let t (i : Fin 2) : ℕ := if i = 0 then 28 else 66
  let x (k : ℕ) := if k ∈ A then xA k else xB k
  let y (k : ℕ) := if k ∈ A then yA k else yB k
  let r (k : ℕ) := if k ∈ A then rA k else rB k
  have g0 : (Finset.Icc 1 39).filter (fun k => f k = 0) = A := by
    ext k
    by_cases h : k ∈ A
    · simp [f, h, sub h]
    · simp [f, h]
  have g1 : (Finset.Icc 1 39).filter (fun k => f k = 1) = Finset.Icc 1 39 \ A := by
    ext k
    by_cases h : k ∈ A <;> simp [f, h]
  refine ⟨39, 0, f, t, x, y, r, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (∑ k ∈ (Finset.Icc 1 39).filter (fun k => f k = 0), k*(k+1)) = _
      rw [g0]
      exact areaA
    · change (∑ k ∈ (Finset.Icc 1 39).filter (fun k => f k = 1), k*(k+1)) = _
      rw [g1]
      exact areaB
  · intro k hk
    by_cases h : k ∈ A
    · simpa [x, y, r, t, f, h] using boundA k h
    · simpa [x, y, r, t, f, h] using boundB k (Finset.mem_sdiff.mpr ⟨hk, h⟩)
  · intro k hk l hl different same
    by_cases ka : k ∈ A <;> by_cases la : l ∈ A
    · simpa [x, y, r, ka, la] using sepA k ka l la different
    · simp [f, ka, la] at same
    · simp [f, ka, la] at same
    · simpa [x, y, r, ka, la] using sepB k (Finset.mem_sdiff.mpr ⟨hk, ka⟩)
        l (Finset.mem_sdiff.mpr ⟨hl, la⟩) different

theorem complete (h : Fits remaining 134) : OMA.R_mo_314229_R1.H2 :=
  finish firstLabels remaining (by decide +kernel) (by decide +kernel)
    known.area (by decide +kernel) first_fits h

#print axioms first_fits
#print axioms complete

end W101.MixedDomino39
