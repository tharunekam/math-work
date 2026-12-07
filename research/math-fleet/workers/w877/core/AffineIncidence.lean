import Std

namespace Erdos159AffineCore

def total {A : Type} : List A → (A → Nat) → Nat
  | [], _ => 0
  | x :: xs, w => w x + total xs w

private theorem const_total {A : Type} (xs : List A) (n : Nat) :
    total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => exact (Nat.zero_mul n).symm
  | cons x xs ih =>
    simp only [total, List.length_cons, Nat.succ_mul, ih]
    exact Nat.add_comm _ _

private theorem add_total {A : Type} (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, ih]
    omega

private theorem mul_total {A : Type} (xs : List A) (c : Nat) (f : A → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => exact (Nat.mul_zero c).symm
  | cons x xs ih => simp only [total, ih, Nat.mul_add]

private theorem mono_total {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))

theorem transpose_total {A B : Type} (xs : List A) (ys : List B) (w : A → B → Nat) :
    total xs (fun x => total ys (w x)) = total ys (fun y => total xs (fun x => w x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [const_total, Nat.mul_zero]
  | cons x xs ih =>
    change total ys (w x) + total xs (fun p => total ys (w p)) =
      total ys (fun i => w x i + total xs (fun p => w p i))
    rw [add_total, ih]

theorem incidence_capacity {P L I : Type} (points : List P) (lines : List L)
    (slots : L → List I) (weight : P → L → I → Nat) (q h : Nat)
    (regular : ∀ p ∈ points, total lines (fun l => total (slots l) (weight p l)) = q)
    (capacity : ∀ l ∈ lines, ∀ i ∈ slots l, total points (fun p => weight p l i) ≤ h) :
    q * points.length ≤ h * total lines (fun l => (slots l).length) := by
  have onLine (l : L) (hl : l ∈ lines) :
      total points (fun p => total (slots l) (weight p l)) ≤ h * (slots l).length := by
    calc
      _ = total (slots l) (fun i => total points (fun p => weight p l i)) :=
        transpose_total points (slots l) (fun p i => weight p l i)
      _ ≤ total (slots l) (fun _ => h) := mono_total _ _ _ (capacity l hl)
      _ = (slots l).length * h := const_total _ _
      _ = _ := Nat.mul_comm _ _
  calc
    q * points.length = points.length * q := Nat.mul_comm _ _
    _ = total points (fun _ => q) := (const_total _ _).symm
    _ ≤ total points (fun p => total lines (fun l => total (slots l) (weight p l))) :=
      mono_total _ _ _ (by
        intro p hp
        simpa only [regular p hp] using Nat.le_refl q)
    _ = total lines (fun l => total points (fun p => total (slots l) (weight p l))) :=
      transpose_total points lines (fun p l => total (slots l) (weight p l))
    _ ≤ total lines (fun l => h * (slots l).length) := mono_total _ _ _ onLine
    _ = _ := mul_total _ _ _

theorem sharp_affine_bound {P L I : Type} (points : List P) (lines : List L)
    (slots : L → List I) (weight : P → L → I → Nat) (core : L → Nat) (q h : Nat)
    (positive : 0 < q) (small : h ≤ q) (lineCount : lines.length = q * q)
    (regular : ∀ p ∈ points, total lines (fun l => total (slots l) (weight p l)) = q)
    (capacity : ∀ l ∈ lines, ∀ i ∈ slots l, total points (fun p => weight p l i) ≤ h)
    (coreCap : ∀ l ∈ lines, core l ≤ 2)
    (disjointCap : ∀ l ∈ lines, core l + (slots l).length ≤ 5) :
    points.length + total lines core ≤ 2 * q * q + 3 * h * q := by
  have incid := incidence_capacity points lines slots weight q h regular capacity
  have localBound (l : L) (hl : l ∈ lines) :
      q * core l + h * (slots l).length ≤ 2 * q + 3 * h := by
    let k := q - h
    have split : q = h + k := by
      dsimp [k]
      omega
    have a := Nat.mul_le_mul_left h (disjointCap l hl)
    have b := Nat.mul_le_mul_left k (coreCap l hl)
    rw [Nat.mul_add] at a
    rw [split, Nat.add_mul]
    omega
  have scaled : (points.length + total lines core) * q ≤ (2 * q * q + 3 * h * q) * q := by
    calc
      _ = q * points.length + q * total lines core := by rw [Nat.mul_comm _ q, Nat.mul_add]
      _ ≤ h * total lines (fun l => (slots l).length) + q * total lines core :=
        Nat.add_le_add_right incid _
      _ = total lines (fun l => q * core l + h * (slots l).length) := by
        rw [add_total, mul_total, mul_total, Nat.add_comm]
      _ ≤ total lines (fun _ => 2 * q + 3 * h) := mono_total _ _ _ localBound
      _ = lines.length * (2 * q + 3 * h) := const_total _ _
      _ = _ := by
        rw [lineCount, Nat.mul_add, Nat.add_mul]
        congr 1 <;> ac_rfl
  exact Nat.le_of_mul_le_mul_right scaled positive

#print axioms Erdos159AffineCore.transpose_total
#print axioms Erdos159AffineCore.incidence_capacity
#print axioms Erdos159AffineCore.sharp_affine_bound

end Erdos159AffineCore

namespace Erdos159Affine75

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

abbrev Line := Fin 9
abbrev Pos := Fin 5
abbrev Point := Fin 6

/-- A line number is 3u+v for the affine function x ↦ ux+v over F₃.
A point number is 3x+y for x ∈ {0,1}, y ∈ F₃. -/
def onLine (l : Line) (p : Point) : Bool :=
  decide (((l.val / 3) * (p.val / 3) + l.val % 3) % 3 = p.val % 3)

def consecutive (i j : Pos) : Bool :=
  decide ((i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val)

inductive Vertex where
  | core (l : Line) (i : Pos)
  | outside (i : Pos) (p : Point)
  deriving DecidableEq

def Adj : Vertex → Vertex → Prop
  | .core l i, .core k j => l = k ∧ consecutive i j = true
  | .core l i, .outside j p => i = j ∧ onLine l p = true
  | .outside j p, .core l i => i = j ∧ onLine l p = true
  | .outside _ _, .outside _ _ => False

def Independent (S : Vertex → Bool) : Prop :=
  ∀ u v, Adj u v → ¬ (S u = true ∧ S v = true)

def lines : List Line := [0,1,2,3,4,5,6,7,8]
def positions : List Pos := [0,1,2,3,4]
def points : List Point := [0,1,2,3,4,5]

def vertices : List Vertex :=
  lines.flatMap (fun l => positions.map (.core l)) ++
    positions.flatMap (fun i => points.map (.outside i))

theorem vertex_enumeration : vertices.length = 75 ∧ vertices.Nodup ∧ ∀ v, v ∈ vertices := by
  refine ⟨by decide, by decide, ?_⟩
  intro v
  cases v with
  | core l i => exact (by decide : ∀ l i, Vertex.core l i ∈ vertices) l i
  | outside i p => exact (by decide : ∀ i p, Vertex.outside i p ∈ vertices) i p

def total {A : Type} : List A → (A → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + total xs f

def size (S : Vertex → Bool) : Nat := total vertices (fun v => (S v).toNat)

private theorem total_add {A : Type} (xs : List A) (f g : A → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih]; omega

private theorem total_mul {A : Type} (xs : List A) (c : Nat) (f : A → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => exact (Nat.mul_zero c).symm
  | cons x xs ih => simp only [total, ih, Nat.mul_add]

private theorem total_mono {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))

private theorem total_zero {A : Type} (xs : List A) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih, Nat.zero_add]

private theorem transpose {A B : Type} (xs : List A) (ys : List B) (w : A → B → Nat) :
    total xs (fun x => total ys (w x)) = total ys (fun y => total xs (fun x => w x y)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x xs ih =>
    change total ys (w x) + total xs (fun a => total ys (w a)) =
      total ys (fun b => w x b + total xs (fun a => w a b))
    rw [total_add, ih]

private theorem total_append {A : Type} (xs ys : List A) (f : A → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

private theorem total_map {A B : Type} (xs : List A) (f : A → B) (g : B → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, total, ih]

private theorem total_flatMap {A B : Type} (xs : List A) (f : A → List B) (g : B → Nat) :
    total (xs.flatMap f) g = total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, total_append, total, ih]

def encode {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

@[simp] theorem read_encode {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (encode f).getLsbD i.val = f i := by
  unfold encode
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dif_pos i.isLt]
  rfl

def outsiderMask (S : Vertex → Bool) (i : Pos) : BitVec 6 := encode (fun p => S (.outside i p))

def touched (m : BitVec 6) (l : Line) : Bool :=
  points.any (fun p => m.getLsbD p.val && onLine l p)

private theorem column_checked : ∀ m : BitVec 6,
    3 * total points (fun p => (m.getLsbD p.val).toNat) ≤
      2 * total lines (fun l => (touched m l).toNat) := by decide

private theorem pentagon_checked : ∀ m : BitVec 5,
    (∀ i j : Pos, consecutive i j = true →
      ¬ (m.getLsbD i.val = true ∧ m.getLsbD j.val = true)) →
    total positions (fun i => (m.getLsbD i.val).toNat) ≤ 2 := by decide

private def cores (S : Vertex → Bool) (l : Line) := total positions (fun i => (S (.core l i)).toNat)
private def outs (S : Vertex → Bool) (i : Pos) := total points (fun p => (S (.outside i p)).toNat)
private def hits (S : Vertex → Bool) (l : Line) :=
  total positions (fun i => (touched (outsiderMask S i) l).toNat)

private theorem size_split (S : Vertex → Bool) :
    size S = total lines (cores S) + total positions (outs S) := by
  change total vertices (fun v => (S v).toNat) =
    total lines (fun l => total positions (fun i => (S (.core l i)).toNat)) +
      total positions (fun i => total points (fun p => (S (.outside i p)).toNat))
  simp only [vertices, total_append, total_flatMap, total_map]

theorem independent_size_le (S : Vertex → Bool) (ind : Independent S) : size S ≤ 36 := by
  have localCap (l : Line) : 3 * cores S l + 2 * hits S l ≤ 12 := by
    let m := encode (fun i => S (.core l i))
    have ringOK : ∀ i j : Pos, consecutive i j = true →
        ¬ (m.getLsbD i.val = true ∧ m.getLsbD j.val = true) := by
      intro i j e
      simpa only [m, read_encode] using ind (.core l i) (.core l j) ⟨rfl, e⟩
    have coreBound : cores S l ≤ 2 := by
      simpa only [cores, m, read_encode] using pentagon_checked m ringOK
    have disjointBits (i : Pos) :
        ¬ (S (.core l i) = true ∧ touched (outsiderMask S i) l = true) := by
      rintro ⟨hc, ht⟩
      obtain ⟨p, _, hp⟩ := List.any_eq_true.mp ht
      have raw : (outsiderMask S i).getLsbD p.val = true ∧ onLine l p = true :=
        Bool.and_eq_true_iff.mp hp
      have read : (outsiderMask S i).getLsbD p.val = S (.outside i p) :=
        read_encode (fun z => S (.outside i z)) p
      have pair : S (.outside i p) = true ∧ onLine l p = true :=
        ⟨read.symm.trans raw.1, raw.2⟩
      exact ind (.core l i) (.outside i p) ⟨rfl, pair.2⟩ ⟨hc, pair.1⟩
    have unit (i : Pos) :
        (S (.core l i)).toNat + (touched (outsiderMask S i) l).toNat ≤ 1 := by
      have ok := disjointBits i
      cases h₁ : S (.core l i) <;> cases h₂ : touched (outsiderMask S i) l <;> simp_all
    have combined : cores S l + hits S l ≤ 5 := calc
      _ = total positions (fun i => (S (.core l i)).toNat + (touched (outsiderMask S i) l).toNat) :=
        (total_add _ _ _).symm
      _ ≤ total positions (fun _ => 1) := total_mono _ _ _ (fun i _ => unit i)
      _ = 5 := by decide
    omega
  have col (i : Pos) :
      3 * outs S i ≤ 2 * total lines (fun l => (touched (outsiderMask S i) l).toNat) := by
    simpa only [outs, outsiderMask, read_encode] using column_checked (outsiderMask S i)
  have inc : 3 * total positions (outs S) ≤ 2 * total lines (hits S) := calc
    _ = total positions (fun i => 3 * outs S i) := (total_mul _ _ _).symm
    _ ≤ total positions (fun i => 2 * total lines (fun l => (touched (outsiderMask S i) l).toNat)) :=
      total_mono _ _ _ (fun i _ => col i)
    _ = 2 * total positions (fun i => total lines (fun l => (touched (outsiderMask S i) l).toNat)) :=
      total_mul _ _ _
    _ = 2 * total lines (hits S) :=
      congrArg (fun n => 2 * n) (transpose positions lines (fun i l => (touched (outsiderMask S i) l).toNat))
  have budget : 3 * total lines (cores S) + 2 * total lines (hits S) ≤ 108 := calc
    _ = total lines (fun l => 3 * cores S l + 2 * hits S l) := by
      rw [total_add, total_mul, total_mul]
    _ ≤ total lines (fun _ => 12) := total_mono _ _ _ (fun l _ => localCap l)
    _ = 108 := by decide
  rw [size_split]
  omega

private def chosen (i : Pos) : Bool := decide (i.val = 0 ∨ i.val = 2)

/-- Take positions zero and two on every pentagon and all outside vertices
in the other three position classes. -/
def witness : Vertex → Bool
  | .core _ i => chosen i
  | .outside i _ => !chosen i

theorem witness_independent : Independent witness := by
  have ringOK : ∀ i j : Pos, consecutive i j = true → ¬ (chosen i = true ∧ chosen j = true) := by decide
  intro u v edge
  cases u with
  | core l i =>
    cases v with
    | core k j => exact ringOK i j edge.2
    | outside j p =>
      have eq : i = j := edge.1
      subst j
      cases e : chosen i <;> simp [witness, e]
  | outside j p =>
    cases v with
    | core l i =>
      have eq : i = j := edge.1
      subst i
      cases e : chosen j <;> simp [witness, e]
    | outside k r => exact edge.elim

theorem independence_number_36 :
    (∀ S : Vertex → Bool, Independent S → size S ≤ 36) ∧
      (Independent witness ∧ size witness = 36) :=
  ⟨independent_size_le, witness_independent, by decide⟩

#print axioms Erdos159Affine75.vertex_enumeration
#print axioms Erdos159Affine75.independent_size_le
#print axioms Erdos159Affine75.witness_independent
#print axioms Erdos159Affine75.independence_number_36

end Erdos159Affine75

namespace Erdos159WeightedLayers

open Erdos159AffineCore (total transpose_total)

/-- Layer j uses the positive threshold j+1. -/
def layer {V : Type} (U : List V) (b : V → Nat) (j : Nat) : List V :=
  U.filter (fun x => decide (j < b x))

/-- Each listed pair is counted once per occurrence when both endpoints belong to D. -/
def edgesIn {V : Type} [DecidableEq V] (E : List (V × V)) (D : List V) : List (V × V) :=
  E.filter (fun e => decide (e.1 ∈ D ∧ e.2 ∈ D))

def maxHeight {V : Type} : List V → (V → Nat) → Nat
  | [], _ => 0
  | x :: xs, b => max (b x) (maxHeight xs b)

private theorem height_le {V : Type} (U : List V) (b : V → Nat) (x : V) (hx : x ∈ U) :
    b x ≤ maxHeight U b := by
  induction U with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with eq | tail
    · subst x
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

private theorem total_mono {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))

private theorem total_congr {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + total xs f = g x + total xs g
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem total_append {A : Type} (xs ys : List A) (f : A → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

private theorem total_scale {A : Type} (xs : List A) (L : Nat) (f : A → Nat) :
    total xs (fun x => L * f x) = L * total xs f := by
  induction xs with
  | nil => exact (Nat.mul_zero L).symm
  | cons x xs ih => simp only [total, ih, Nat.mul_add]

private theorem count_below (H n : Nat) :
    total (List.range H) (fun j => if j < n then 1 else 0) = min H n := by
  induction H with
  | zero => simp [total]
  | succ k ih =>
    rw [List.range_succ, total_append, ih]
    change min k n + ((if k < n then 1 else 0) + 0) = min (k + 1) n
    by_cases lt : k < n
    · have next : k + 1 ≤ n := lt
      simp only [if_pos lt, Nat.min_eq_left (Nat.le_of_lt lt), Nat.min_eq_left next, Nat.add_zero]
    · have le : n ≤ k := by omega
      simp only [if_neg lt, Nat.min_eq_right le, Nat.min_eq_right (Nat.le_trans le (Nat.le_succ k)),
        Nat.add_zero]

private theorem layer_length {V : Type} (U : List V) (b : V → Nat) (j : Nat) :
    (layer U b j).length = total U (fun x => if j < b x then 1 else 0) := by
  induction U with
  | nil => rfl
  | cons x xs ih =>
    unfold layer at ih ⊢
    by_cases h : j < b x
    · simp [h, ih, total, Nat.add_comm]
    · simp [h, ih, total]

/-- Vertical counting identity: each vertex appears in exactly b(x) threshold layers. -/
theorem layer_cardinality_sum {V : Type} (U : List V) (b : V → Nat) (H : Nat)
    (bounded : ∀ x ∈ U, b x ≤ H) :
    total (List.range H) (fun j => (layer U b j).length) = total U b := by
  calc
    _ = total (List.range H) (fun j => total U (fun x => if j < b x then 1 else 0)) :=
      total_congr _ _ _ (fun j _ => layer_length U b j)
    _ = total U (fun x => total (List.range H) (fun j => if j < b x then 1 else 0)) :=
      transpose_total _ _ _
    _ = total U b := total_congr _ _ _ (fun x hx =>
      (count_below H (b x)).trans (Nat.min_eq_right (bounded x hx)))

private theorem induced_layer {V : Type} [DecidableEq V] (U : List V) (E : List (V × V))
    (b : V → Nat) (located : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U) (j : Nat) :
    edgesIn E (layer U b j) = layer E (fun e => min (b e.1) (b e.2)) j := by
  apply List.filter_congr
  intro e he
  obtain ⟨hx, hy⟩ := located e he
  simp [layer, hx, hy, Nat.lt_min]

/-- Each edge is counted once at every threshold reached by both endpoints. -/
theorem edge_layer_sum {V : Type} [DecidableEq V] (U : List V) (E : List (V × V))
    (b : V → Nat) (located : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U) :
    total (List.range (maxHeight U b)) (fun j => (edgesIn E (layer U b j)).length) =
      total E (fun e => min (b e.1) (b e.2)) := by
  calc
    _ = total (List.range (maxHeight U b))
        (fun j => (layer E (fun e => min (b e.1) (b e.2)) j).length) :=
      total_congr _ _ _ (fun j _ => congrArg List.length (induced_layer U E b located j))
    _ = _ := layer_cardinality_sum _ _ _ (fun e he =>
      Nat.le_trans (Nat.min_le_left _ _) (height_le U b e.1 (located e he).1))

theorem weighted_edges_le_layers {V : Type} [DecidableEq V] (U : List V) (E : List (V × V))
    (b : V → Nat) (w : V × V → Nat) (located : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U)
    (weights : ∀ e ∈ E, w e ≤ min (b e.1) (b e.2)) :
    total E w ≤ total (List.range (maxHeight U b)) (fun j => (edgesIn E (layer U b j)).length) := by
  rw [edge_layer_sum U E b located]
  exact total_mono E _ _ weights

/-- A density bound on each induced threshold layer bounds the total weight. -/
theorem weighted_layer_density_bound {V : Type} [DecidableEq V] (U : List V) (E : List (V × V))
    (b : V → Nat) (w : V × V → Nat) (L : Nat)
    (located : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U)
    (weights : ∀ e ∈ E, w e ≤ min (b e.1) (b e.2))
    (density : ∀ j ∈ List.range (maxHeight U b),
      (edgesIn E (layer U b j)).length ≤ L * (layer U b j).length) :
    total E w ≤ L * total U b := by
  calc
    _ ≤ total (List.range (maxHeight U b)) (fun j => (edgesIn E (layer U b j)).length) :=
      weighted_edges_le_layers U E b w located weights
    _ ≤ total (List.range (maxHeight U b)) (fun j => L * (layer U b j).length) :=
      total_mono _ _ _ density
    _ = L * total (List.range (maxHeight U b)) (fun j => (layer U b j).length) := total_scale _ _ _
    _ = _ := congrArg (fun n => L * n) (layer_cardinality_sum U b _ (height_le U b))

#print axioms Erdos159WeightedLayers.layer_cardinality_sum
#print axioms Erdos159WeightedLayers.edge_layer_sum
#print axioms Erdos159WeightedLayers.weighted_edges_le_layers
#print axioms Erdos159WeightedLayers.weighted_layer_density_bound

end Erdos159WeightedLayers
