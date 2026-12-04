import Mathlib

/-!
# Finite normalization of the remaining four-corner hole budgets

UNCOMPILED SOURCE: this file has not been checked by Lean in this review.
It proposes kernel-checkable `decide` proofs; no native_decide, external oracle,
admitted theorem, physical packing symmetry, or certificate symmetry is used.

Corner order is (NW, NE, SW, SE). Admissible means each corner is at least two,
each of the four adjacent sums is at least five, and the corner total is 12..15.
The geometric inequalities are assumptions here, not conclusions about packings.

`compose g h` means geometric g after h. `act` transports counts by the inverse
corner map. In row/column coordinates rot90 means (r,c) ↦ (34-c,r), so its count
permutation is (NE,SE,NW,SW). Transpose and row reflection agree with the planned
independent physical symmetry bridge, but this file does not invoke that bridge.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

namespace Packing35.BudgetNormalization

universe u

abbrev Quad (α : Type u) := α × α × α × α
abbrev Budget := Quad ℕ
abbrev FiniteBudget := Quad (Fin 10)

inductive D4
  | identity | rot90 | rot180 | rot270
  | reflectRows | reflectColumns | transpose | antiTranspose
  deriving DecidableEq

def allSymmetries : List D4 :=
  [.identity, .rot90, .rot180, .rot270, .reflectRows,
   .reflectColumns, .transpose, .antiTranspose]

/-- Explicit computable enumeration avoids the derived completeness rewrite. -/
instance : Fintype D4 where
  elems := allSymmetries.toFinset
  complete := by
    intro g
    apply List.mem_toFinset.mpr
    cases g <;> simp [allSymmetries]

/-- Action on a tuple of labels or counts, using the inverse corner map. -/
def act {α : Type u} : D4 → Quad α → Quad α
  | .identity, b => b
  | .rot90, b => (b.2.1, b.2.2.2, b.1, b.2.2.1)
  | .rot180, b => (b.2.2.2, b.2.2.1, b.2.1, b.1)
  | .rot270, b => (b.2.2.1, b.1, b.2.2.2, b.2.1)
  | .reflectRows, b => (b.2.2.1, b.2.2.2, b.1, b.2.1)
  | .reflectColumns, b => (b.2.1, b.1, b.2.2.2, b.2.2.1)
  | .transpose, b => (b.1, b.2.2.1, b.2.1, b.2.2.2)
  | .antiTranspose, b => (b.2.2.2, b.2.1, b.2.2.1, b.1)

/-- Composition is geometric composition: g after h. -/
def compose : D4 → D4 → D4
  | .identity, .identity => .identity
  | .identity, .rot90 => .rot90
  | .identity, .rot180 => .rot180
  | .identity, .rot270 => .rot270
  | .identity, .reflectRows => .reflectRows
  | .identity, .reflectColumns => .reflectColumns
  | .identity, .transpose => .transpose
  | .identity, .antiTranspose => .antiTranspose
  | .rot90, .identity => .rot90
  | .rot90, .rot90 => .rot180
  | .rot90, .rot180 => .rot270
  | .rot90, .rot270 => .identity
  | .rot90, .reflectRows => .antiTranspose
  | .rot90, .reflectColumns => .transpose
  | .rot90, .transpose => .reflectRows
  | .rot90, .antiTranspose => .reflectColumns
  | .rot180, .identity => .rot180
  | .rot180, .rot90 => .rot270
  | .rot180, .rot180 => .identity
  | .rot180, .rot270 => .rot90
  | .rot180, .reflectRows => .reflectColumns
  | .rot180, .reflectColumns => .reflectRows
  | .rot180, .transpose => .antiTranspose
  | .rot180, .antiTranspose => .transpose
  | .rot270, .identity => .rot270
  | .rot270, .rot90 => .identity
  | .rot270, .rot180 => .rot90
  | .rot270, .rot270 => .rot180
  | .rot270, .reflectRows => .transpose
  | .rot270, .reflectColumns => .antiTranspose
  | .rot270, .transpose => .reflectColumns
  | .rot270, .antiTranspose => .reflectRows
  | .reflectRows, .identity => .reflectRows
  | .reflectRows, .rot90 => .transpose
  | .reflectRows, .rot180 => .reflectColumns
  | .reflectRows, .rot270 => .antiTranspose
  | .reflectRows, .reflectRows => .identity
  | .reflectRows, .reflectColumns => .rot180
  | .reflectRows, .transpose => .rot90
  | .reflectRows, .antiTranspose => .rot270
  | .reflectColumns, .identity => .reflectColumns
  | .reflectColumns, .rot90 => .antiTranspose
  | .reflectColumns, .rot180 => .reflectRows
  | .reflectColumns, .rot270 => .transpose
  | .reflectColumns, .reflectRows => .rot180
  | .reflectColumns, .reflectColumns => .identity
  | .reflectColumns, .transpose => .rot270
  | .reflectColumns, .antiTranspose => .rot90
  | .transpose, .identity => .transpose
  | .transpose, .rot90 => .reflectColumns
  | .transpose, .rot180 => .antiTranspose
  | .transpose, .rot270 => .reflectRows
  | .transpose, .reflectRows => .rot270
  | .transpose, .reflectColumns => .rot90
  | .transpose, .transpose => .identity
  | .transpose, .antiTranspose => .rot180
  | .antiTranspose, .identity => .antiTranspose
  | .antiTranspose, .rot90 => .reflectRows
  | .antiTranspose, .rot180 => .transpose
  | .antiTranspose, .rot270 => .reflectColumns
  | .antiTranspose, .reflectRows => .rot90
  | .antiTranspose, .reflectColumns => .rot270
  | .antiTranspose, .transpose => .rot180
  | .antiTranspose, .antiTranspose => .identity

def inverse : D4 → D4
  | .rot90 => .rot270
  | .rot270 => .rot90
  | g => g

theorem d4_card : Fintype.card D4 = 8 := by decide

theorem compose_associative :
    ∀ g h k : D4, compose (compose g h) k = compose g (compose h k) := by decide

theorem compose_identity :
    ∀ g : D4, compose .identity g = g ∧ compose g .identity = g := by decide

theorem compose_inverse :
    ∀ g : D4, compose (inverse g) g = .identity ∧
      compose g (inverse g) = .identity := by decide

theorem act_identity {α : Type u} (b : Quad α) : act .identity b = b := rfl

theorem act_compose {α : Type u} (g h : D4) (b : Quad α) :
    act (compose g h) b = act g (act h b) := by
  cases g <;> cases h <;> rfl

theorem act_inverse {α : Type u} (g : D4) (b : Quad α) :
    act (inverse g) (act g b) = b := by
  cases g <;> rfl

/-- Actual geometric maps on the four vertices of a square. -/
def squareMap : D4 → Bool × Bool → Bool × Bool
  | .identity, p => p
  | .rot90, p => (!p.2, p.1)
  | .rot180, p => (!p.1, !p.2)
  | .rot270, p => (p.2, !p.1)
  | .reflectRows, p => (!p.1, p.2)
  | .reflectColumns, p => (p.1, !p.2)
  | .transpose, p => (p.2, p.1)
  | .antiTranspose, p => (!p.2, !p.1)

def cornerCoords (i : Fin 4) : Bool × Bool :=
  (decide (2 ≤ i.val), decide (i.val % 2 = 1))

def pick {α : Type u} (b : Quad α) (i : Fin 4) : α :=
  if i.val = 0 then b.1 else if i.val = 1 then b.2.1
  else if i.val = 2 then b.2.2.1 else b.2.2.2

def sourceCorner (g : D4) (i : Fin 4) : Fin 4 :=
  pick (act g ((0 : Fin 4), 1, 2, 3)) i

def adjacent (i j : Fin 4) : Prop :=
  (i.val / 2 = j.val / 2 ∧ i.val % 2 ≠ j.val % 2) ∨
  (i.val % 2 = j.val % 2 ∧ i.val / 2 ≠ j.val / 2)

instance adjacentDecidable (i j : Fin 4) : Decidable (adjacent i j) := by
  unfold adjacent
  infer_instance

theorem squareMap_compose :
    ∀ g h : D4, ∀ p : Bool × Bool,
      squareMap (compose g h) p = squareMap g (squareMap h p) := by decide

theorem sourceCorner_geometric :
    ∀ g : D4, ∀ i : Fin 4,
      squareMap g (cornerCoords (sourceCorner g i)) = cornerCoords i := by decide

theorem sourceCorner_bijective :
    ∀ g : D4, Function.Bijective (sourceCorner g) := by decide

theorem sourceCorner_faithful :
    ∀ g h : D4, (∀ i : Fin 4, sourceCorner g i = sourceCorner h i) → g = h := by decide

theorem sourceCorner_preserves_adjacency :
    ∀ g : D4, ∀ i j : Fin 4,
      adjacent (sourceCorner g i) (sourceCorner g j) ↔ adjacent i j := by decide

def total (b : Budget) : ℕ := b.1 + b.2.1 + b.2.2.1 + b.2.2.2
def cross (b : Budget) : ℕ := 15 - total b

def Admissible (b : Budget) : Prop :=
  2 ≤ b.1 ∧ 2 ≤ b.2.1 ∧ 2 ≤ b.2.2.1 ∧ 2 ≤ b.2.2.2 ∧
  5 ≤ b.1 + b.2.1 ∧ 5 ≤ b.1 + b.2.2.1 ∧
  5 ≤ b.2.1 + b.2.2.2 ∧ 5 ≤ b.2.2.1 + b.2.2.2 ∧
  12 ≤ total b ∧ total b ≤ 15

instance admissibleDecidable : DecidablePred Admissible := fun b => by
  unfold Admissible total
  infer_instance

theorem total_act (g : D4) (b : Budget) : total (act g b) = total b := by
  rcases b with ⟨a,b,c,d⟩
  cases g <;> dsimp [act, total] <;> omega

theorem cross_act (g : D4) (b : Budget) : cross (act g b) = cross b := by
  simp only [cross, total_act]

theorem admissible_act (g : D4) (b : Budget) (h : Admissible b) :
    Admissible (act g b) := by
  rcases b with ⟨a,b,c,d⟩
  cases g <;> dsimp [act, Admissible, total] at h ⊢ <;> omega

theorem admissible_coordinate_bounds (b : Budget) (h : Admissible b) :
    b.1 < 10 ∧ b.2.1 < 10 ∧ b.2.2.1 < 10 ∧ b.2.2.2 < 10 := by
  rcases b with ⟨a,b,c,d⟩
  dsimp [Admissible, total] at h ⊢
  omega

theorem corner_total_add_cross (b : Budget) (h : Admissible b) :
    total b + cross b = 15 := by
  unfold cross
  have upper : total b ≤ 15 := h.2.2.2.2.2.2.2.2.2
  omega

def values (b : FiniteBudget) : Budget :=
  (b.1.val, b.2.1.val, b.2.2.1.val, b.2.2.2.val)

def finiteAdmissible : Finset FiniteBudget :=
  Finset.univ.filter (fun b => Admissible (values b))

theorem admissible_finite_lift (b : Budget) (h : Admissible b) :
    ∃ f : FiniteBudget, values f = b ∧ f ∈ finiteAdmissible := by
  rcases admissible_coordinate_bounds b h with ⟨ha,hb,hc,hd⟩
  let f : FiniteBudget :=
    (⟨b.1,ha⟩, ⟨b.2.1,hb⟩, ⟨b.2.2.1,hc⟩, ⟨b.2.2.2,hd⟩)
  refine ⟨f, rfl, ?_⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ f, h⟩

/-- Complete explicit directed list; its completeness is proved below. -/
def directed : Finset Budget := {
  (2,3,3,4),
  (2,3,3,5),
  (2,3,3,6),
  (2,3,3,7),
  (2,3,4,3),
  (2,3,4,4),
  (2,3,4,5),
  (2,3,4,6),
  (2,3,5,2),
  (2,3,5,3),
  (2,3,5,4),
  (2,3,5,5),
  (2,3,6,2),
  (2,3,6,3),
  (2,3,6,4),
  (2,3,7,2),
  (2,3,7,3),
  (2,3,8,2),
  (2,4,3,3),
  (2,4,3,4),
  (2,4,3,5),
  (2,4,3,6),
  (2,4,4,2),
  (2,4,4,3),
  (2,4,4,4),
  (2,4,4,5),
  (2,4,5,2),
  (2,4,5,3),
  (2,4,5,4),
  (2,4,6,2),
  (2,4,6,3),
  (2,4,7,2),
  (2,5,3,2),
  (2,5,3,3),
  (2,5,3,4),
  (2,5,3,5),
  (2,5,4,2),
  (2,5,4,3),
  (2,5,4,4),
  (2,5,5,2),
  (2,5,5,3),
  (2,5,6,2),
  (2,6,3,2),
  (2,6,3,3),
  (2,6,3,4),
  (2,6,4,2),
  (2,6,4,3),
  (2,6,5,2),
  (2,7,3,2),
  (2,7,3,3),
  (2,7,4,2),
  (2,8,3,2),
  (3,2,2,5),
  (3,2,2,6),
  (3,2,2,7),
  (3,2,2,8),
  (3,2,3,4),
  (3,2,3,5),
  (3,2,3,6),
  (3,2,3,7),
  (3,2,4,3),
  (3,2,4,4),
  (3,2,4,5),
  (3,2,4,6),
  (3,2,5,3),
  (3,2,5,4),
  (3,2,5,5),
  (3,2,6,3),
  (3,2,6,4),
  (3,2,7,3),
  (3,3,2,4),
  (3,3,2,5),
  (3,3,2,6),
  (3,3,2,7),
  (3,3,3,3),
  (3,3,3,4),
  (3,3,3,5),
  (3,3,3,6),
  (3,3,4,2),
  (3,3,4,3),
  (3,3,4,4),
  (3,3,4,5),
  (3,3,5,2),
  (3,3,5,3),
  (3,3,5,4),
  (3,3,6,2),
  (3,3,6,3),
  (3,3,7,2),
  (3,4,2,3),
  (3,4,2,4),
  (3,4,2,5),
  (3,4,2,6),
  (3,4,3,2),
  (3,4,3,3),
  (3,4,3,4),
  (3,4,3,5),
  (3,4,4,2),
  (3,4,4,3),
  (3,4,4,4),
  (3,4,5,2),
  (3,4,5,3),
  (3,4,6,2),
  (3,5,2,3),
  (3,5,2,4),
  (3,5,2,5),
  (3,5,3,2),
  (3,5,3,3),
  (3,5,3,4),
  (3,5,4,2),
  (3,5,4,3),
  (3,5,5,2),
  (3,6,2,3),
  (3,6,2,4),
  (3,6,3,2),
  (3,6,3,3),
  (3,6,4,2),
  (3,7,2,3),
  (3,7,3,2),
  (4,2,2,4),
  (4,2,2,5),
  (4,2,2,6),
  (4,2,2,7),
  (4,2,3,3),
  (4,2,3,4),
  (4,2,3,5),
  (4,2,3,6),
  (4,2,4,3),
  (4,2,4,4),
  (4,2,4,5),
  (4,2,5,3),
  (4,2,5,4),
  (4,2,6,3),
  (4,3,2,3),
  (4,3,2,4),
  (4,3,2,5),
  (4,3,2,6),
  (4,3,3,2),
  (4,3,3,3),
  (4,3,3,4),
  (4,3,3,5),
  (4,3,4,2),
  (4,3,4,3),
  (4,3,4,4),
  (4,3,5,2),
  (4,3,5,3),
  (4,3,6,2),
  (4,4,2,3),
  (4,4,2,4),
  (4,4,2,5),
  (4,4,3,2),
  (4,4,3,3),
  (4,4,3,4),
  (4,4,4,2),
  (4,4,4,3),
  (4,4,5,2),
  (4,5,2,3),
  (4,5,2,4),
  (4,5,3,2),
  (4,5,3,3),
  (4,5,4,2),
  (4,6,2,3),
  (4,6,3,2),
  (5,2,2,3),
  (5,2,2,4),
  (5,2,2,5),
  (5,2,2,6),
  (5,2,3,3),
  (5,2,3,4),
  (5,2,3,5),
  (5,2,4,3),
  (5,2,4,4),
  (5,2,5,3),
  (5,3,2,3),
  (5,3,2,4),
  (5,3,2,5),
  (5,3,3,2),
  (5,3,3,3),
  (5,3,3,4),
  (5,3,4,2),
  (5,3,4,3),
  (5,3,5,2),
  (5,4,2,3),
  (5,4,2,4),
  (5,4,3,2),
  (5,4,3,3),
  (5,4,4,2),
  (5,5,2,3),
  (5,5,3,2),
  (6,2,2,3),
  (6,2,2,4),
  (6,2,2,5),
  (6,2,3,3),
  (6,2,3,4),
  (6,2,4,3),
  (6,3,2,3),
  (6,3,2,4),
  (6,3,3,2),
  (6,3,3,3),
  (6,3,4,2),
  (6,4,2,3),
  (6,4,3,2),
  (7,2,2,3),
  (7,2,2,4),
  (7,2,3,3),
  (7,3,2,3),
  (7,3,3,2),
  (8,2,2,3)
}

/-- The forty lexicographically minimal orbit representatives. -/
def representatives : Finset Budget := {
  (2,3,3,4),
  (2,3,3,5),
  (2,3,3,6),
  (2,3,3,7),
  (2,3,4,3),
  (2,3,4,4),
  (2,3,4,5),
  (2,3,4,6),
  (2,3,5,2),
  (2,3,5,3),
  (2,3,5,4),
  (2,3,5,5),
  (2,3,6,2),
  (2,3,6,3),
  (2,3,6,4),
  (2,3,7,2),
  (2,3,7,3),
  (2,3,8,2),
  (2,4,4,2),
  (2,4,4,3),
  (2,4,4,4),
  (2,4,4,5),
  (2,4,5,2),
  (2,4,5,3),
  (2,4,5,4),
  (2,4,6,2),
  (2,4,6,3),
  (2,4,7,2),
  (2,5,5,2),
  (2,5,5,3),
  (2,5,6,2),
  (3,3,3,3),
  (3,3,3,4),
  (3,3,3,5),
  (3,3,3,6),
  (3,3,4,4),
  (3,3,4,5),
  (3,4,4,3),
  (3,4,4,4),
  (3,4,5,3)
}

/-- The only exhaustive enumeration over all 10^4 bounded input tuples.
This equality connects the explicit data to the mathematical predicate. -/
theorem enumeration_complete : finiteAdmissible.image values = directed := by decide

theorem mem_directed_iff (b : Budget) : b ∈ directed ↔ Admissible b := by
  constructor
  · intro hb
    rw [← enumeration_complete] at hb
    rcases Finset.mem_image.mp hb with ⟨f,hf,heq⟩
    have valid : Admissible (values f) := (Finset.mem_filter.mp hf).2
    exact heq ▸ valid
  · intro h
    rcases admissible_finite_lift b h with ⟨f,hv,hf⟩
    rw [← enumeration_complete]
    exact Finset.mem_image.mpr ⟨f,hf,hv⟩

theorem directed_card : directed.card = 207 := by decide
theorem representatives_card : representatives.card = 40 := by decide

theorem directed_total_counts :
    (directed.filter (fun b => total b = 12)).card = 19 ∧
    (directed.filter (fun b => total b = 13)).card = 36 ∧
    (directed.filter (fun b => total b = 14)).card = 60 ∧
    (directed.filter (fun b => total b = 15)).card = 92 := by decide

theorem representative_total_counts :
    (representatives.filter (fun b => total b = 12)).card = 5 ∧
    (representatives.filter (fun b => total b = 13)).card = 7 ∧
    (representatives.filter (fun b => total b = 14)).card = 12 ∧
    (representatives.filter (fun b => total b = 15)).card = 16 := by decide

def key (b : Budget) : ℕ :=
  1000 * b.1 + 100 * b.2.1 + 10 * b.2.2.1 + b.2.2.2

def LexLE (a b : Budget) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧
  (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧
  (a.2.2.1 < b.2.2.1 ∨ (a.2.2.1 = b.2.2.1 ∧ a.2.2.2 ≤ b.2.2.2)))))

instance lexLEDecidable (a b : Budget) : Decidable (LexLE a b) := by
  unfold LexLE
  infer_instance

/-- Ties retain the first symmetry in the explicitly fixed list. -/
def normalizingSymmetry (b : Budget) : D4 :=
  allSymmetries.foldl
    (fun best g => if key (act g b) < key (act best b) then g else best) .identity

def normalize (b : Budget) : Budget := act (normalizingSymmetry b) b

theorem normalize_has_witness (b : Budget) :
    ∃ g : D4, act g b = normalize b := ⟨normalizingSymmetry b, rfl⟩

theorem total_normalize (b : Budget) : total (normalize b) = total b :=
  total_act _ _

theorem cross_normalize (b : Budget) : cross (normalize b) = cross b :=
  cross_act _ _

theorem representatives_admissible : representatives ⊆ directed := by decide

/-- Every finite admissible tuple computes to one of the forty representatives. -/
theorem normalization_check :
    ∀ b ∈ directed, normalize b ∈ representatives := by decide

theorem representatives_fixed :
    ∀ b ∈ representatives, normalize b = b := by decide

theorem normalization_minimal :
    ∀ b ∈ directed, ∀ g : D4, LexLE (normalize b) (act g b) := by decide

theorem normalization_invariant :
    ∀ b ∈ directed, ∀ g : D4, normalize (act g b) = normalize b := by decide

theorem representative_orbits_disjoint :
    ∀ r ∈ representatives, ∀ s ∈ representatives, ∀ g : D4,
      act g r = s → r = s := by decide

/-- Main finite-normalization result, with no artificial upper bound assumption. -/
theorem normalize_mem_representatives (b : Budget) (h : Admissible b) :
    normalize b ∈ representatives :=
  normalization_check b ((mem_directed_iff b).mpr h)

theorem natural_forty_cases (b : Budget) (h : Admissible b) :
    ∃ g : D4, act g b ∈ representatives :=
  ⟨normalizingSymmetry b, normalize_mem_representatives b h⟩

theorem normalization_idempotent (b : Budget) (h : Admissible b) :
    normalize (normalize b) = normalize b :=
  representatives_fixed _ (normalize_mem_representatives b h)

/-- Equal normal forms characterize exactly the D4 orbits on admissible tuples. -/
theorem orbit_iff_normalize_eq (b c : Budget) (hb : Admissible b)
    (_hc : Admissible c) :
    (∃ g : D4, act g b = c) ↔ normalize b = normalize c := by
  constructor
  · rintro ⟨g,rfl⟩
    exact (normalization_invariant b ((mem_directed_iff b).mpr hb) g).symm
  · intro h
    refine ⟨compose (inverse (normalizingSymmetry c)) (normalizingSymmetry b), ?_⟩
    rw [act_compose]
    change act (inverse (normalizingSymmetry c)) (normalize b) = c
    rw [h]
    exact act_inverse (normalizingSymmetry c) c

theorem normalized_image_exact : directed.image normalize = representatives := by
  ext b
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨a,ha,rfl⟩
    exact normalization_check a ha
  · intro h
    exact Finset.mem_image.mpr
      ⟨b, representatives_admissible h, representatives_fixed b h⟩

def c3333 : Budget := (3,3,3,3)

theorem c3333_is_representative : c3333 ∈ representatives := by decide
theorem c3333_fixed : ∀ g : D4, act g c3333 = c3333 := by decide

/-- Set arithmetic only: this does not assert a refutation of C3333. -/
theorem representatives_erase_c3333_card :
    (representatives.erase c3333).card = 39 := by decide

theorem remaining_total_counts :
    ((representatives.erase c3333).filter (fun b => total b = 12)).card = 4 ∧
    ((representatives.erase c3333).filter (fun b => total b = 13)).card = 7 ∧
    ((representatives.erase c3333).filter (fun b => total b = 14)).card = 12 ∧
    ((representatives.erase c3333).filter (fun b => total b = 15)).card = 16 := by decide

end Packing35.BudgetNormalization

/- A future bounded compiler run must inspect every axiom report below. -/
#print axioms Packing35.BudgetNormalization.d4_card
#print axioms Packing35.BudgetNormalization.compose_associative
#print axioms Packing35.BudgetNormalization.compose_identity
#print axioms Packing35.BudgetNormalization.compose_inverse
#print axioms Packing35.BudgetNormalization.act_identity
#print axioms Packing35.BudgetNormalization.act_compose
#print axioms Packing35.BudgetNormalization.act_inverse
#print axioms Packing35.BudgetNormalization.squareMap_compose
#print axioms Packing35.BudgetNormalization.sourceCorner_geometric
#print axioms Packing35.BudgetNormalization.sourceCorner_bijective
#print axioms Packing35.BudgetNormalization.sourceCorner_faithful
#print axioms Packing35.BudgetNormalization.sourceCorner_preserves_adjacency
#print axioms Packing35.BudgetNormalization.total_act
#print axioms Packing35.BudgetNormalization.cross_act
#print axioms Packing35.BudgetNormalization.admissible_act
#print axioms Packing35.BudgetNormalization.admissible_coordinate_bounds
#print axioms Packing35.BudgetNormalization.corner_total_add_cross
#print axioms Packing35.BudgetNormalization.admissible_finite_lift
#print axioms Packing35.BudgetNormalization.enumeration_complete
#print axioms Packing35.BudgetNormalization.mem_directed_iff
#print axioms Packing35.BudgetNormalization.directed_card
#print axioms Packing35.BudgetNormalization.representatives_card
#print axioms Packing35.BudgetNormalization.directed_total_counts
#print axioms Packing35.BudgetNormalization.representative_total_counts
#print axioms Packing35.BudgetNormalization.normalize_has_witness
#print axioms Packing35.BudgetNormalization.total_normalize
#print axioms Packing35.BudgetNormalization.cross_normalize
#print axioms Packing35.BudgetNormalization.representatives_admissible
#print axioms Packing35.BudgetNormalization.normalization_check
#print axioms Packing35.BudgetNormalization.representatives_fixed
#print axioms Packing35.BudgetNormalization.normalization_minimal
#print axioms Packing35.BudgetNormalization.normalization_invariant
#print axioms Packing35.BudgetNormalization.representative_orbits_disjoint
#print axioms Packing35.BudgetNormalization.normalize_mem_representatives
#print axioms Packing35.BudgetNormalization.natural_forty_cases
#print axioms Packing35.BudgetNormalization.normalization_idempotent
#print axioms Packing35.BudgetNormalization.orbit_iff_normalize_eq
#print axioms Packing35.BudgetNormalization.normalized_image_exact
#print axioms Packing35.BudgetNormalization.c3333_is_representative
#print axioms Packing35.BudgetNormalization.c3333_fixed
#print axioms Packing35.BudgetNormalization.representatives_erase_c3333_card
#print axioms Packing35.BudgetNormalization.remaining_total_counts
