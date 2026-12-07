import OMAReductions.R_mo_314229_R1

/-! Five full-width 470 by 154 bands from the first certified 350-square inventory. -/
namespace W101.FiveWideBands
open OMA.S_mo_314229

private structure Entry where
  x : ℕ
  y : ℕ
  upright : Bool

def FitsIn (A : Finset ℕ) (width height : ℕ) : Prop :=
  ∃ (x y : ℕ → ℕ) (r : ℕ → Bool),
    (∀ k ∈ A, x k + wd k (r k) ≤ width ∧ y k + ht k (r k) ≤ height) ∧
    ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k

private def bounded (width height : ℕ) (row : ℕ → Entry) (k : ℕ) : Bool :=
  decide ((row k).x + wd k (row k).upright ≤ width ∧
    (row k).y + ht k (row k).upright ≤ height)

private def separated (row : ℕ → Entry) (k l : ℕ) : Bool :=
  decide (k = l ∨ (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y)

private theorem fits_of_rows (keys : List ℕ) (width height : ℕ) (row : ℕ → Entry)
    (hb : keys.all (bounded width height row) = true)
    (hs : keys.all (fun k => keys.all (separated row k)) = true) :
    FitsIn keys.toFinset width height := by
  refine ⟨fun k => (row k).x, fun k => (row k).y, fun k => (row k).upright, ?_, ?_⟩
  · intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp hb k (List.mem_toFinset.mp hk))
  · intro k hk l hl hne
    have h := List.all_eq_true.mp hs k (List.mem_toFinset.mp hk)
    have v := List.all_eq_true.mp h l (List.mem_toFinset.mp hl)
    unfold separated at v
    exact (of_decide_eq_true v).resolve_left hne

theorem stack {A B : Finset ℕ} {w u v : ℕ}
    (ha : FitsIn A w u) (hb : FitsIn B w v) : FitsIn (A ∪ B) w (u + v) := by
  obtain ⟨ax, ay, ar, ab, as⟩ := ha
  obtain ⟨bx, byy, br, bb, bs⟩ := hb
  refine ⟨(fun k => if k ∈ A then ax k else bx k),
    (fun k => if k ∈ A then ay k else u + byy k),
    (fun k => if k ∈ A then ar k else br k), ?_, ?_⟩
  · intro k hk
    by_cases h : k ∈ A
    · simp only [if_pos h]
      obtain ⟨hx, hy⟩ := ab k h
      exact ⟨hx, by omega⟩
    · simp only [if_neg h]
      obtain ⟨hx, hy⟩ := bb k ((Finset.mem_union.mp hk).resolve_left h)
      exact ⟨hx, by omega⟩
  · intro k hk l hl hne
    by_cases h : k ∈ A
    · by_cases q : l ∈ A
      · simp only [if_pos h, if_pos q]
        exact as k h l q hne
      · simp only [if_pos h, if_neg q]
        exact Or.inr (Or.inr (Or.inl (by have hy := (ab k h).2; omega)))
    · have h' := (Finset.mem_union.mp hk).resolve_left h
      by_cases q : l ∈ A
      · simp only [if_neg h, if_pos q]
        exact Or.inr (Or.inr (Or.inr (by have hy := (ab l q).2; omega)))
      · simp only [if_neg h, if_neg q]
        have q' := (Finset.mem_union.mp hl).resolve_left q
        rcases bs k h' l q' hne with a | a | a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))

def inventory350 : Finset ℕ := ([6, 7, 11, 12, 13, 18, 23, 26, 30, 31, 39, 41, 45, 46, 50, 61, 62, 65, 66, 73, 75, 80, 81, 84, 86, 88, 89, 93, 96, 97, 98] : List ℕ).toFinset

def complement470 : Finset ℕ := Finset.Icc 1 100 \ inventory350

namespace Band1

private def keys : List ℕ := [1, 2, 3, 4, 5, 9, 10, 16, 17, 19, 25, 33, 34, 35, 37, 43, 48, 51, 59, 67, 68, 69, 72, 76, 77, 85, 87, 94]
def inventory : Finset ℕ := keys.toFinset

private def row : ℕ → Entry
  | 1 => ⟨3, 0, true⟩
  | 2 => ⟨0, 0, false⟩
  | 3 => ⟨0, 2, false⟩
  | 4 => ⟨427, 106, false⟩
  | 5 => ⟨4, 0, false⟩
  | 9 => ⟨0, 16, false⟩
  | 10 => ⟨0, 5, true⟩
  | 16 => ⟨95, 18, false⟩
  | 17 => ⟨95, 0, true⟩
  | 19 => ⟨378, 87, false⟩
  | 25 => ⟨10, 0, false⟩
  | 33 => ⟨398, 73, false⟩
  | 34 => ⟨112, 0, false⟩
  | 35 => ⟨0, 25, false⟩
  | 37 => ⟨432, 73, false⟩
  | 43 => ⟨427, 110, true⟩
  | 48 => ⟨378, 106, false⟩
  | 51 => ⟨95, 34, false⟩
  | 59 => ⟨36, 0, true⟩
  | 67 => ⟨310, 87, false⟩
  | 68 => ⟨165, 85, true⟩
  | 69 => ⟨95, 85, false⟩
  | 72 => ⟨398, 0, true⟩
  | 76 => ⟨233, 78, false⟩
  | 77 => ⟨233, 0, true⟩
  | 85 => ⟨147, 0, false⟩
  | 87 => ⟨310, 0, false⟩
  | 94 => ⟨0, 60, false⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem realized : FitsIn inventory 470 154 :=
  fits_of_rows keys 470 154 row (by decide +kernel) (by decide +kernel)

theorem area : (∑ k ∈ inventory, k * (k + 1)) = 470 * 154 := by decide +kernel

theorem complete (rest : FitsIn (complement470 \ inventory) 470 316) :
    FitsIn complement470 470 470 := by
  have eqn : inventory ∪ (complement470 \ inventory) = complement470 := by decide +kernel
  have h := stack realized rest
  rw [eqn] at h
  exact h

end Band1

namespace Band2

private def keys : List ℕ := [2, 3, 4, 5, 8, 14, 16, 17, 19, 21, 33, 34, 36, 38, 42, 48, 51, 59, 67, 68, 69, 71, 76, 77, 85, 87, 95]
def inventory : Finset ℕ := keys.toFinset

private def row : ℕ → Entry
  | 2 => ⟨4, 0, true⟩
  | 3 => ⟨0, 0, false⟩
  | 4 => ⟨428, 106, true⟩
  | 5 => ⟨0, 3, false⟩
  | 8 => ⟨6, 0, false⟩
  | 14 => ⟨0, 8, false⟩
  | 16 => ⟨96, 18, false⟩
  | 17 => ⟨96, 0, true⟩
  | 19 => ⟨379, 87, false⟩
  | 21 => ⟨15, 0, true⟩
  | 33 => ⟨399, 72, true⟩
  | 34 => ⟨113, 0, false⟩
  | 36 => ⟨0, 22, true⟩
  | 38 => ⟨432, 72, true⟩
  | 42 => ⟨428, 111, true⟩
  | 48 => ⟨379, 106, false⟩
  | 51 => ⟨96, 34, false⟩
  | 59 => ⟨36, 0, false⟩
  | 67 => ⟨311, 87, false⟩
  | 68 => ⟨166, 85, true⟩
  | 69 => ⟨96, 85, false⟩
  | 71 => ⟨399, 0, true⟩
  | 76 => ⟨234, 78, false⟩
  | 77 => ⟨234, 0, true⟩
  | 85 => ⟨148, 0, false⟩
  | 87 => ⟨311, 0, false⟩
  | 95 => ⟨0, 59, false⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem realized : FitsIn inventory 470 154 :=
  fits_of_rows keys 470 154 row (by decide +kernel) (by decide +kernel)

theorem area : (∑ k ∈ inventory, k * (k + 1)) = 470 * 154 := by decide +kernel

theorem complete (rest : FitsIn (complement470 \ inventory) 470 316) :
    FitsIn complement470 470 470 := by
  have eqn : inventory ∪ (complement470 \ inventory) = complement470 := by decide +kernel
  have h := stack realized rest
  rw [eqn] at h
  exact h

end Band2

namespace Band3

private def keys : List ℕ := [2, 3, 4, 5, 8, 14, 16, 17, 19, 22, 33, 34, 37, 38, 42, 48, 51, 58, 67, 68, 69, 71, 76, 77, 85, 87, 95]
def inventory : Finset ℕ := keys.toFinset

private def row : ℕ → Entry
  | 2 => ⟨4, 0, true⟩
  | 3 => ⟨0, 0, false⟩
  | 4 => ⟨428, 106, true⟩
  | 5 => ⟨0, 3, false⟩
  | 8 => ⟨6, 0, false⟩
  | 14 => ⟨0, 8, false⟩
  | 16 => ⟨96, 18, false⟩
  | 17 => ⟨96, 0, true⟩
  | 19 => ⟨379, 87, false⟩
  | 22 => ⟨15, 0, false⟩
  | 33 => ⟨399, 72, true⟩
  | 34 => ⟨113, 0, false⟩
  | 37 => ⟨0, 22, false⟩
  | 38 => ⟨432, 72, true⟩
  | 42 => ⟨428, 111, true⟩
  | 48 => ⟨379, 106, false⟩
  | 51 => ⟨96, 34, false⟩
  | 58 => ⟨38, 0, true⟩
  | 67 => ⟨311, 87, false⟩
  | 68 => ⟨166, 85, true⟩
  | 69 => ⟨96, 85, false⟩
  | 71 => ⟨399, 0, true⟩
  | 76 => ⟨234, 78, false⟩
  | 77 => ⟨234, 0, true⟩
  | 85 => ⟨148, 0, false⟩
  | 87 => ⟨311, 0, false⟩
  | 95 => ⟨0, 59, false⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem realized : FitsIn inventory 470 154 :=
  fits_of_rows keys 470 154 row (by decide +kernel) (by decide +kernel)

theorem area : (∑ k ∈ inventory, k * (k + 1)) = 470 * 154 := by decide +kernel

theorem complete (rest : FitsIn (complement470 \ inventory) 470 316) :
    FitsIn complement470 470 470 := by
  have eqn : inventory ∪ (complement470 \ inventory) = complement470 := by decide +kernel
  have h := stack realized rest
  rw [eqn] at h
  exact h

end Band3

namespace Band4

private def keys : List ℕ := [1, 2, 3, 4, 5, 8, 14, 16, 17, 19, 22, 33, 34, 35, 38, 42, 48, 51, 58, 67, 68, 69, 72, 76, 77, 85, 87, 95]
def inventory : Finset ℕ := keys.toFinset

private def row : ℕ → Entry
  | 1 => ⟨0, 3, false⟩
  | 2 => ⟨0, 0, true⟩
  | 3 => ⟨2, 0, true⟩
  | 4 => ⟨0, 4, false⟩
  | 5 => ⟨427, 106, true⟩
  | 8 => ⟨5, 0, false⟩
  | 14 => ⟨0, 8, true⟩
  | 16 => ⟨95, 18, false⟩
  | 17 => ⟨95, 0, true⟩
  | 19 => ⟨378, 87, false⟩
  | 22 => ⟨14, 0, true⟩
  | 33 => ⟨398, 73, false⟩
  | 34 => ⟨112, 0, false⟩
  | 35 => ⟨0, 23, false⟩
  | 38 => ⟨432, 73, true⟩
  | 42 => ⟨427, 112, false⟩
  | 48 => ⟨378, 106, false⟩
  | 51 => ⟨95, 34, false⟩
  | 58 => ⟨36, 0, false⟩
  | 67 => ⟨310, 87, false⟩
  | 68 => ⟨165, 85, true⟩
  | 69 => ⟨95, 85, false⟩
  | 72 => ⟨398, 0, true⟩
  | 76 => ⟨233, 78, false⟩
  | 77 => ⟨233, 0, true⟩
  | 85 => ⟨147, 0, false⟩
  | 87 => ⟨310, 0, false⟩
  | 95 => ⟨0, 58, true⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem realized : FitsIn inventory 470 154 :=
  fits_of_rows keys 470 154 row (by decide +kernel) (by decide +kernel)

theorem area : (∑ k ∈ inventory, k * (k + 1)) = 470 * 154 := by decide +kernel

theorem complete (rest : FitsIn (complement470 \ inventory) 470 316) :
    FitsIn complement470 470 470 := by
  have eqn : inventory ∪ (complement470 \ inventory) = complement470 := by decide +kernel
  have h := stack realized rest
  rw [eqn] at h
  exact h

end Band4

namespace Band5

private def keys : List ℕ := [1, 2, 3, 4, 5, 8, 14, 16, 17, 19, 22, 33, 34, 36, 38, 42, 48, 51, 59, 67, 68, 69, 72, 76, 77, 85, 87, 94]
def inventory : Finset ℕ := keys.toFinset

private def row : ℕ → Entry
  | 1 => ⟨0, 3, false⟩
  | 2 => ⟨0, 0, true⟩
  | 3 => ⟨2, 0, true⟩
  | 4 => ⟨0, 4, false⟩
  | 5 => ⟨427, 106, true⟩
  | 8 => ⟨5, 0, false⟩
  | 14 => ⟨0, 8, true⟩
  | 16 => ⟨95, 18, false⟩
  | 17 => ⟨95, 0, true⟩
  | 19 => ⟨378, 87, false⟩
  | 22 => ⟨14, 0, true⟩
  | 33 => ⟨398, 73, false⟩
  | 34 => ⟨112, 0, false⟩
  | 36 => ⟨0, 23, true⟩
  | 38 => ⟨432, 73, true⟩
  | 42 => ⟨427, 112, false⟩
  | 48 => ⟨378, 106, false⟩
  | 51 => ⟨95, 34, false⟩
  | 59 => ⟨36, 0, true⟩
  | 67 => ⟨310, 87, false⟩
  | 68 => ⟨165, 85, true⟩
  | 69 => ⟨95, 85, false⟩
  | 72 => ⟨398, 0, true⟩
  | 76 => ⟨233, 78, false⟩
  | 77 => ⟨233, 0, true⟩
  | 85 => ⟨147, 0, false⟩
  | 87 => ⟨310, 0, false⟩
  | 94 => ⟨0, 60, false⟩
  | _ => ⟨0, 0, false⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem realized : FitsIn inventory 470 154 :=
  fits_of_rows keys 470 154 row (by decide +kernel) (by decide +kernel)

theorem area : (∑ k ∈ inventory, k * (k + 1)) = 470 * 154 := by decide +kernel

theorem complete (rest : FitsIn (complement470 \ inventory) 470 316) :
    FitsIn complement470 470 470 := by
  have eqn : inventory ∪ (complement470 \ inventory) = complement470 := by decide +kernel
  have h := stack realized rest
  rw [eqn] at h
  exact h

end Band5

#print axioms Band1.realized
#print axioms Band1.area
#print axioms Band1.complete
#print axioms Band2.realized
#print axioms Band2.area
#print axioms Band2.complete
#print axioms Band3.realized
#print axioms Band3.area
#print axioms Band3.complete
#print axioms Band4.realized
#print axioms Band4.area
#print axioms Band4.complete
#print axioms Band5.realized
#print axioms Band5.area
#print axioms Band5.complete
#print axioms stack

end W101.FiveWideBands
