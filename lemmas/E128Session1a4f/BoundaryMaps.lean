import Mathlib.Data.Fintype.Basic

/-! # Six boundary maps for the first literal-core Vega donor

Session `sess-20261214-0603-1a4f`.
The original Vega16 labels, two donor labelings, and domain-three masks are
copied literally from W9061604's `f-only-donors/verify.py` and `VegaDonors.lean`
at `cab699ae1168696a0bef6ff3be234429737df6b2`.

Each map deletes one of the six crown vertices of the first donor. Every
remaining edge maps to an edge of the second donor, every original core
vertex maps into its domain-three heavy set, and no active vertex maps to
the forbidden coordinate zero. These finite facts do not assert the full
first-donor sparse-half theorem.
-/

namespace E128Session1a4f.BoundaryMaps

abbrev V16 := Fin 16
abbrev X := Fin 14

/-- The exact undirected edge list in the original registered labels. -/
def edges : List (Nat × Nat) :=
  [(0,3),(0,4),(0,5),(0,8),(0,11),
   (1,4),(1,5),(1,6),(1,8),(1,11),
   (2,5),(2,6),(2,7),(2,8),(2,11),
   (3,6),(3,7),(3,9),(3,12),
   (4,7),(4,9),(4,12),(5,9),(5,12),
   (6,10),(6,13),(7,10),(7,13),
   (8,9),(8,13),(8,14),(9,10),(9,15),
   (10,11),(10,14),(11,12),(11,15),
   (12,13),(12,14),(13,15),(14,15)]

def vegaRel (i j : V16) : Prop :=
  (i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges

instance : DecidableRel vegaRel := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The arithmetic rule used by the immutable Python source. -/
def upperRule (i j : Nat) : Prop :=
  (i < 8 ∧ j < 8 ∧ 3 ≤ (j - i) % 8 ∧ (j - i) % 8 ≤ 5) ∨
  (i < 8 ∧ (j = 8 + i / 3 ∨ j = 11 + i / 3)) ∨
  (8 ≤ i ∧ j < 14 ∧ (j = i + 1 ∨ (i = 8 ∧ j = 13))) ∨
  (j = 14 ∧ (i = 8 ∨ i = 10 ∨ i = 12)) ∨
  (j = 15 ∧ (i = 9 ∨ i = 11 ∨ i = 13 ∨ i = 14))

instance (i j : Nat) : Decidable (upperRule i j) := by
  unfold upperRule
  infer_instance

def sourceRule (i j : V16) : Prop :=
  (i.val < j.val ∧ upperRule i.val j.val) ∨
  (j.val < i.val ∧ upperRule j.val i.val)

instance : DecidableRel sourceRule := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- Finite literal comparison with the original edge-generation rule. -/
theorem graph_matches_source : ∀ i j : V16, vegaRel i j ↔ sourceRule i j := by
  decide +kernel

/-- The second donor uses original label fourteen at coordinate thirteen. -/
def vertex (second : Bool) (i : X) : V16 :=
  ⟨(if second && decide (i.val = 13) then 14 else i.val) % 16,
    Nat.mod_lt _ (by decide)⟩

def donorRel (second : Bool) (i j : X) : Prop :=
  vegaRel (vertex second i) (vertex second j)

instance (second : Bool) : DecidableRel (donorRel second) := fun _ _ =>
  inferInstanceAs (Decidable (vegaRel _ _))

namespace Original

/- The next definitions are copied literally from the original graph and donor
sources, with only the namespace changed to avoid declaring their module. -/
abbrev V := Fin 8 ⊕ Fin 8

def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance

def fromLabel (n : Nat) : V :=
  if h : n < 8 then .inl ⟨n, h⟩
  else .inr ⟨(n - 8) % 8, Nat.mod_lt _ (by decide)⟩

def vertex (second : Bool) (i : X) : V :=
  fromLabel (if second && decide (i.val = 13) then 14 else i.val)

end Original

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
/-- Exact comparison to the literal original Sum-type adjacency and label map. -/
theorem donor_matches_original : ∀ (second : Bool) (i j : X),
    donorRel second i j ↔ Original.adj (Original.vertex second i) (Original.vertex second j) := by
  decide +kernel

def active (k : Fin 6) (i : X) : Prop := i.val ≠ 8 + k.val

instance (k : Fin 6) (i : X) : Decidable (active k i) :=
  inferInstanceAs (Decidable (i.val ≠ 8 + k.val))

/-- Literal `heavyMasks[3]` and `occupiedMasks[3]` from `VegaDonors.lean`. -/
def selected3 (i : X) : Bool := (766 : Nat).testBit i.val
def occupied3 (i : X) : Bool := (16382 : Nat).testBit i.val

/-- Rows correspond to deletion of original vertices 8, 9, 10, 11, 12, 13.
The unused coordinate is sent to zero only as a total-function convention. -/
def maps : Array (Array Nat) := #[
  #[9,7,6,5,4,3,2,1,0,12,11,10,9,5],
  #[3,4,5,6,7,9,1,2,12,0,5,9,10,11],
  #[3,4,5,6,7,9,1,2,12,3,0,9,10,11],
  #[9,7,6,5,4,3,2,1,10,9,5,0,12,11],
  #[3,4,5,6,7,9,1,2,9,10,11,12,0,5],
  #[3,4,5,6,7,9,1,2,9,10,11,12,3,0]
]

def image (k : Fin 6) (i : X) : X :=
  ⟨((maps[k.val]!)[i.val]!) % 14, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem preserves_edges : ∀ (k : Fin 6) (i j : X),
    active k i → active k j → donorRel false i j →
      donorRel true (image k i) (image k j) := by
  decide +kernel

/-- The same homomorphism statement written using the original graph formulas. -/
theorem original_preserves_edges (k : Fin 6) (i j : X)
    (hi : active k i) (hj : active k j)
    (h : Original.adj (Original.vertex false i) (Original.vertex false j)) :
    Original.adj (Original.vertex true (image k i)) (Original.vertex true (image k j)) :=
  (donor_matches_original true _ _).mp
    (preserves_edges k i j hi hj ((donor_matches_original false i j).mpr h))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem core_image : ∀ (k : Fin 6) (i : X), i.val < 8 →
    selected3 (image k i) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem image_occupied : ∀ (k : Fin 6) (i : X), active k i →
    occupied3 (image k i) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem all_core_active : ∀ (k : Fin 6) (i : X), i.val < 8 → active k i := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem selected_literal : ∀ i : X,
    selected3 i = true ↔ (1 ≤ i.val ∧ i.val ≤ 7) ∨ i.val = 9 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem occupied_literal : ∀ i : X, occupied3 i = true ↔ i.val ≠ 0 := by
  decide +kernel

#print axioms graph_matches_source
#print axioms donor_matches_original
#print axioms preserves_edges
#print axioms original_preserves_edges
#print axioms core_image
#print axioms image_occupied
#print axioms all_core_active
#print axioms selected_literal
#print axioms occupied_literal

end E128Session1a4f.BoundaryMaps
