import H11Obstruction
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace H11InsertionPacking

open H11Obstruction (mark)

/-- The actual 2,049 distinct old marks, indexed as on the H11 witness. -/
def Old : Set ℕ := {m | ∃ k < 2049, mark k = m}

def leftIndex (p : ℕ) := p / 2050 % 2050
def rightIndex (p : ℕ) := p % 2050
def otherIndex (p : ℕ) := p / 2050 / 2050
def other (x p : ℕ) := if otherIndex p = 2049 then x else mark (otherIndex p)

/-- A finite function from old mark values to row labels. No search-tree law
is assumed: the checker directly tests each required function value. -/
inductive Tags where
  | empty
  | node (key value : ℕ) (lower upper : Tags)

def put : Tags → ℕ → ℕ → Tags
  | .empty, m, k => .node m k .empty .empty
  | .node v label l r, m, k =>
      if m < v then .node v label (put l m k) r
      else if m = v then .node v k l r
      else .node v label l (put r m k)

def lookup : Tags → ℕ → ℕ
  | .empty, _ => 50
  | .node v label l r, m =>
      if m < v then lookup l m else if m = v then label else lookup r m

def build : List ℕ → ℕ → Tags → Tags
  | [], _, T => T
  | p :: ps, k, T =>
      let T := put (put T (mark (leftIndex p)) k) (mark (rightIndex p)) k
      let T := if otherIndex p < 2049 then put T (mark (otherIndex p)) k else T
      build ps (k+1) T

def RowOK (x : ℕ) (tag : ℕ → ℕ) (k p : ℕ) : Prop :=
  leftIndex p ≤ rightIndex p ∧ rightIndex p < 2049 ∧ otherIndex p ≤ 2049 ∧
    x + other x p = mark (leftIndex p) + mark (rightIndex p) ∧
    tag (mark (leftIndex p)) = k ∧ tag (mark (rightIndex p)) = k ∧
    (otherIndex p = 2049 ∨ tag (mark (otherIndex p)) = k)

instance (x : ℕ) (tag : ℕ → ℕ) (k p : ℕ) : Decidable (RowOK x tag k p) := by
  unfold RowOK
  infer_instance

def slots (x : ℕ) (tag : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | k, p :: ps => decide (RowOK x tag k p) && slots x tag (k+1) ps

def checked (x : ℕ) (ps : List ℕ) : Bool :=
  decide (ps.length = 50) && slots x (lookup (build ps 0 .empty)) 0 ps

private theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem slot_sound {x : ℕ} {tag : ℕ → ℕ} (ps : List ℕ) (start k : ℕ)
    (hv : slots x tag start ps = true) (hk : k < ps.length) :
    ∃ p, RowOK x tag (start+k) p := by
  induction ps generalizing start k with
  | nil => simp at hk
  | cons p ps ih =>
    have hp := both hv
    have hrow : RowOK x tag start p := of_decide_eq_true hp.1
    cases k with
    | zero => exact ⟨p, by simpa using hrow⟩
    | succ k =>
      have hr := ih (start+1) k hp.2 (by simpa using hk)
      have he : start+1+k = start+(k+1) := by omega
      rw [he] at hr
      exact hr

/-- The sentinel otherIndex=2049 represents the new summand x for the
collision 2x=b+c. It supplies no deletable old mark in that position. -/
theorem row_forces_label {x k p : ℕ} (hx : x ∉ Old) {tag : ℕ → ℕ} (h : RowOK x tag k p)
    (D : Finset ℕ) (restored : IsSidon (insert x (Old \ (D : Set ℕ)))) :
    ∃ m ∈ D, tag m = k := by
  obtain ⟨hij, hj, hk, he, hti, htj, htk⟩ := h
  have hoi : mark (leftIndex p) ∈ Old := ⟨_, lt_of_le_of_lt hij hj, rfl⟩
  have hoj : mark (rightIndex p) ∈ Old := ⟨_, hj, rfl⟩
  by_contra hn
  have hiD : mark (leftIndex p) ∉ D := fun hmem => hn ⟨_, hmem, hti⟩
  have hjD : mark (rightIndex p) ∉ D := fun hmem => hn ⟨_, hmem, htj⟩
  have ho : other x p ∈ insert x (Old \ (D : Set ℕ)) := by
    by_cases hs : otherIndex p = 2049
    · simp [other, hs]
    · have hr : otherIndex p < 2049 := by omega
      have htag : tag (mark (otherIndex p)) = k := htk.resolve_left hs
      have hnot : mark (otherIndex p) ∉ D := fun hmem => hn ⟨_, hmem, htag⟩
      have old : mark (otherIndex p) ∈ Old := ⟨_, hr, rfl⟩
      simpa [other, hs] using (Set.mem_insert_of_mem x
        (show mark (otherIndex p) ∈ Old \ (D : Set ℕ) from ⟨old,hnot⟩))
  have bad := restored x (Set.mem_insert _ _) (mark (leftIndex p))
    (Set.mem_insert_of_mem _ ⟨hoi,hiD⟩) (other x p) ho (mark (rightIndex p))
    (Set.mem_insert_of_mem _ ⟨hoj,hjD⟩) he
  rcases bad with h | h
  · apply hx
    rw [h.1]
    exact hoi
  · apply hx
    rw [h.1]
    exact hoj

theorem packing_sound {x : ℕ} (hx : x ∉ Old) (ps : List ℕ) (hc : checked x ps = true)
    (D : Finset ℕ) (restored : IsSidon (insert x (Old \ (D : Set ℕ)))) : 50 ≤ D.card := by
  let tag := lookup (build ps 0 .empty)
  have hh := both hc
  have hlen : ps.length = 50 := of_decide_eq_true hh.1
  have hslots : slots x tag 0 ps = true := hh.2
  have hsub : Finset.range 50 ⊆ D.image tag := by
    intro k hk
    have kk : k < ps.length := by rw [hlen]; exact Finset.mem_range.mp hk
    obtain ⟨p, hp⟩ := slot_sound ps 0 k hslots kk
    have hp' : RowOK x tag k p := by simpa using hp
    obtain ⟨m, hm, he⟩ := row_forces_label hx hp' D restored
    exact Finset.mem_image.mpr ⟨m, hm, he⟩
  calc
    50 = (Finset.range 50).card := by simp
    _ ≤ (D.image tag).card := Finset.card_le_card hsub
    _ ≤ D.card := Finset.card_image_le

end H11InsertionPacking
