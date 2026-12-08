import Mathlib

namespace Erdos132.LowerExceptionalPalette

abbrev Point := Fin 9 × Fin 9

/-- F9 encoding a+bi, where i^2=-1 and a,b in {0,1,2}. -/
def sub9 (a b : ℕ) : ℕ :=
  (a%3+3-b%3)%3 + 3*((a/3+3-b/3)%3)

def mul9 (a b : ℕ) : ℕ :=
  (a%3*(b%3)+9-(a/3)*(b/3))%3 +
    3*((a%3*(b/3)+(a/3)*(b%3))%3)

def norm (p q : Point) : ℕ :=
  mul9 (sub9 p.1.val q.1.val) (sub9 p.2.val q.2.val)

def allowed (p q : Point) : Bool :=
  (norm p q == 0) || (norm p q == 1) || (norm p q == 3)

def O : Point := (0,0)
def E : Point := (1,1)

def cand : Fin 7 → Point :=
  ![(0,1),(0,7),(1,0),(1,3),(2,2),(3,1),(7,0)]

set_option maxHeartbeats 0 in
theorem anchor_candidates : ∀ p : Point,
    allowed p O = true → allowed p E = true →
    p=O ∨ p=E ∨ ∃ i : Fin 7, p=cand i := by decide

theorem no_three_extra : ∀ i j k : Fin 7,
    i≠j → i≠k → j≠k →
    allowed (cand i) (cand j)=true →
    allowed (cand i) (cand k)=true →
    allowed (cand j) (cand k)=true → False := by decide

/-- Every compatible pair of extra sites touches both anchors with zero
norm, and the extra pair itself has zero norm. -/
theorem pair_zero_neighbors : ∀ i j : Fin 7,
    i≠j → allowed (cand i) (cand j)=true →
    (norm O (cand i)=0 ∨ norm O (cand j)=0) ∧
    (norm E (cand i)=0 ∨ norm E (cand j)=0) ∧
    norm (cand i) (cand j)=0 := by decide

/-- Weighted support bound once the anchor table is transferred. -/
theorem weighted_support {α : Type*} (S : Finset α) (w : α → ℕ)
    (hw : ∀ a ∈ S, w a ≤ 3)
    (hshape : S.card ≤ 3 ∨ (S.card ≤ 4 ∧ ∀ a ∈ S, w a ≤ 1)) :
    ∑ a ∈ S, w a ≤ 9 := by
  rcases hshape with h | ⟨h,hunit⟩
  · calc
      ∑ a ∈ S, w a ≤ ∑ _a ∈ S, 3 := Finset.sum_le_sum hw
      _ = S.card*3 := by simp [Nat.mul_comm]
      _ ≤ 9 := by omega
  · calc
      ∑ a ∈ S, w a ≤ ∑ _a ∈ S, 1 := Finset.sum_le_sum hunit
      _ = S.card := by simp
      _ ≤ 9 := by omega

/-- A fiber of size at most three contributes at most its own size in
unordered internal edges. Multiplication by two avoids division. -/
theorem local_rare_budget (w : ℕ) (hw : w≤3) :
    w*(w-1) ≤ 2*w := by
  interval_cases w <;> decide

theorem aggregate_rare_budget {α : Type*} (S : Finset α) (w : α → ℕ)
    (hw : ∀ a ∈ S, w a≤3) :
    ∑ a ∈ S, (w a*(w a-1)) ≤ 2*(∑ a ∈ S, w a) := by
  calc
    ∑ a ∈ S, (w a*(w a-1)) ≤ ∑ a ∈ S, 2*w a :=
      Finset.sum_le_sum (fun a ha => local_rare_budget (w a) (hw a ha))
    _ = 2*(∑ a ∈ S, w a) := by rw [Finset.mul_sum]

/-- If all high edges are diameter edges, a triangle fiber excludes every
other nonsingleton fiber. For at most five occupied residue fibers this
bounds the number of original sites by ten. -/
theorem diameter_fiber_bound {α : Type*} [Fintype α] (w : α → ℕ)
    (hcard : Fintype.card α ≤ 5) (hw : ∀ a, w a ≤ 3)
    (htri : ∀ a b, a ≠ b → w a=3 → w b≤1) :
    (∑ a, w a) ≤ 10 := by
  classical
  by_cases h : ∃ a, w a=3
  · obtain ⟨a,ha⟩ := h
    have hrest : (∑ b ∈ Finset.univ.erase a, w b) ≤
        (Finset.univ.erase a).card := by
      calc
        ∑ b ∈ Finset.univ.erase a, w b ≤ ∑ _b ∈ Finset.univ.erase a, 1 := by
          apply Finset.sum_le_sum
          intro b hb
          exact htri a b (Ne.symm (Finset.mem_erase.mp hb).1) ha
        _ = _ := by simp
    have hcount : (Finset.univ.erase a).card ≤ Fintype.card α := by
      simpa using Finset.card_le_card (Finset.erase_subset a (Finset.univ : Finset α))
    have he := Finset.sum_erase_add (Finset.univ : Finset α) w (Finset.mem_univ a)
    omega
  · have htwo : ∀ a, w a≤2 := by
      intro a
      have hne : w a≠3 := fun hh => h ⟨a,hh⟩
      have hle := hw a
      omega
    calc
      ∑ a, w a ≤ ∑ _a : α, 2 := Finset.sum_le_sum (fun a _ => htwo a)
      _ = Fintype.card α*2 := by simp [Nat.mul_comm]
      _ ≤ 10 := by omega

end Erdos132.LowerExceptionalPalette

#print axioms Erdos132.LowerExceptionalPalette.anchor_candidates
#print axioms Erdos132.LowerExceptionalPalette.no_three_extra
#print axioms Erdos132.LowerExceptionalPalette.pair_zero_neighbors
#print axioms Erdos132.LowerExceptionalPalette.weighted_support
#print axioms Erdos132.LowerExceptionalPalette.local_rare_budget
#print axioms Erdos132.LowerExceptionalPalette.aggregate_rare_budget
#print axioms Erdos132.LowerExceptionalPalette.diameter_fiber_bound
