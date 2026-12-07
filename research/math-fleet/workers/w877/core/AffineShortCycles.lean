import AffineIncidence

/-! Short cycles in a pentagon gadget over an abstract line-point incidence system. -/
namespace AffinePentagons

inductive Vertex (Line Point : Type) where
  | core (pos : Fin 5) (line : Line)
  | outside (pos : Fin 5) (point : Point)

abbrev Step (i j : Fin 5) : Prop :=
  (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val

variable {L P : Type}

def Adj (inc : L → P → Prop) : Vertex L P → Vertex L P → Prop
  | .core i l, .core j m => l = m ∧ i ≠ j ∧ Step i j
  | .core i l, .outside j p => i = j ∧ inc l p
  | .outside i p, .core j l => i = j ∧ inc l p
  | .outside _ _, .outside _ _ => False

structure Square {V : Type} (R : V → V → Prop) (a b c d : V) : Prop where
  ab : R a b
  bc : R b c
  cd : R c d
  da : R d a
  ac : a ≠ c
  bd : b ≠ d

theorem Square.rot {V : Type} {R : V → V → Prop} {a b c d : V}
    (w : Square R a b c d) : Square R b c d a :=
  ⟨w.bc, w.cd, w.da, w.ab, w.bd, Ne.symm w.ac⟩

/-- Distinct endpoints on every two-edge segment, together with irreflexive
adjacency, give a simple five-cycle. -/
structure Pentagon {V : Type} (R : V → V → Prop) (a b c d e : V) : Prop where
  ab : R a b
  bc : R b c
  cd : R c d
  de : R d e
  ea : R e a
  eb : e ≠ b
  ac : a ≠ c
  bd : b ≠ d
  ce : c ≠ e
  da : d ≠ a

theorem Pentagon.rot {V : Type} {R : V → V → Prop} {a b c d e : V}
    (w : Pentagon R a b c d e) : Pentagon R b c d e a :=
  ⟨w.bc, w.cd, w.de, w.ea, w.ab, w.ac, w.bd, w.ce, w.da, w.eb⟩

variable {inc : L → P → Prop}

/-- Distinct lines meet in at most one point. -/
def LinearIncidence (inc : L → P → Prop) : Prop :=
  ∀ (l m : L) (x y : P), inc l x → inc m x → inc l y → inc m y → l = m ∨ x = y

private theorem squareStartsOnCore (lin : LinearIncidence inc) {a b c d : Vertex L P}
    (w : Square (Adj inc) a b c d) : ∃ i l, a = .core i l := by
  cases a with
  | core i l => exact ⟨i, l, rfl⟩
  | outside i x =>
    exfalso
    obtain ⟨ab, bc, cd, da, ac, bd⟩ := w
    cases b with
    | outside j y => exact ab
    | core j l =>
      cases d with
      | outside k z => exact da
      | core k m =>
        cases c with
        | core s n =>
          simp only [Adj] at ab bc cd da
          grind
        | outside s y =>
          simp only [Adj] at ab bc cd da
          have eq := lin l m x y ab.2 da.2 bc.2 cd.2
          grind

set_option maxRecDepth 4096 in
private theorem stepHasNoSquare : ∀ (a b c d : Fin 5),
    Step a b → Step b c → Step c d → Step d a → a ≠ c → b ≠ d → False := by
  decide

/-- The entire incidence gadget is four-cycle-free. -/
theorem noSquare (lin : LinearIncidence inc) {a b c d : Vertex L P}
    (w : Square (Adj inc) a b c d) : False := by
  obtain ⟨i, l, rfl⟩ := squareStartsOnCore lin w
  obtain ⟨j, m, rfl⟩ := squareStartsOnCore lin w.rot
  obtain ⟨k, n, rfl⟩ := squareStartsOnCore lin w.rot.rot
  obtain ⟨s, o, rfl⟩ := squareStartsOnCore lin w.rot.rot.rot
  obtain ⟨ab, bc, cd, da, ac, bd⟩ := w
  simp only [Adj] at ab bc cd da
  apply stepHasNoSquare i j k s ab.2.2 bc.2.2 cd.2.2 da.2.2
  · intro h
    exact ac (by grind)
  · intro h
    exact bd (by grind)

private theorem pentagonStartsOnCore {a b c d e : Vertex L P}
    (w : Pentagon (Adj inc) a b c d e) : ∃ i l, a = .core i l := by
  cases a with
  | core i l => exact ⟨i, l, rfl⟩
  | outside i x =>
    exfalso
    obtain ⟨ab, bc, cd, de, ea, eb, _, _, _, _⟩ := w
    cases b <;> cases e <;> cases c <;> cases d <;>
      simp only [Adj] at ab bc cd de ea <;> grind

/-- Every five-cycle lies on one marked line, even for nonlinear incidence. -/
theorem pentagonOnOneLine {a b c d e : Vertex L P}
    (w : Pentagon (Adj inc) a b c d e) :
    ∃ (l : L) (i j k s t : Fin 5),
      a = .core i l ∧ b = .core j l ∧ c = .core k l ∧
      d = .core s l ∧ e = .core t l ∧ Pentagon Step i j k s t := by
  obtain ⟨i, l, rfl⟩ := pentagonStartsOnCore w
  obtain ⟨j, m, rfl⟩ := pentagonStartsOnCore w.rot
  obtain ⟨k, n, rfl⟩ := pentagonStartsOnCore w.rot.rot
  obtain ⟨s, o, rfl⟩ := pentagonStartsOnCore w.rot.rot.rot
  obtain ⟨t, p, rfl⟩ := pentagonStartsOnCore w.rot.rot.rot.rot
  obtain ⟨ab, bc, cd, de, ea, eb, ac, bd, ce, da⟩ := w
  simp only [Adj] at ab bc cd de ea
  have hm : l = m := ab.1
  have hn : m = n := bc.1
  have ho : n = o := cd.1
  have hp : o = p := de.1
  cases hm
  cases hn
  cases ho
  cases hp
  refine ⟨l, i, j, k, s, t, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨ab.2.2, bc.2.2, cd.2.2, de.2.2, ea.2.2, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

private theorem stepNoTriangle : ∀ i j k : Fin 5, Step i j → Step j k → Step k i → False := by
  decide

theorem noTriangle {a b c : Vertex L P}
    (ab : Adj inc a b) (bc : Adj inc b c) (ca : Adj inc c a) : False := by
  cases a <;> cases b <;> cases c <;> simp only [Adj] at ab bc ca <;> grind [stepNoTriangle]

abbrev incidenceThree (l p : Fin 9) : Prop :=
  ((l.val / 3) * (p.val / 3) + l.val % 3) % 3 = p.val % 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem linearThree : LinearIncidence incidenceThree := by
  unfold LinearIncidence
  decide

theorem noSquareThree {a b c d : Vertex (Fin 9) (Fin 9)}
    (w : Square (Adj incidenceThree) a b c d) : False :=
  noSquare linearThree w

#print axioms AffinePentagons.noTriangle
#print axioms AffinePentagons.noSquareThree
#print axioms AffinePentagons.noSquare
#print axioms AffinePentagons.pentagonOnOneLine

end AffinePentagons

namespace Erdos159Affine75Geometry

open Erdos159Affine75

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private abbrev Inc (l : Line) (p : Point) : Prop := onLine l p = true

/-- The six allowed points are the first six labels in the full affine plane over F₃. -/
private def fullPoint (p : Point) : Fin 9 := ⟨p.val, Nat.lt_trans p.isLt (by decide)⟩

private theorem linear : AffinePentagons.LinearIncidence Inc := by
  intro l m x y a b c d
  have step (l : Line) (z : Point) (h : Inc l z) :
      AffinePentagons.incidenceThree l (fullPoint z) := of_decide_eq_true h
  rcases AffinePentagons.linearThree l m (fullPoint x) (fullPoint y)
      (step l x a) (step m x b) (step l y c) (step m y d) with h | h
  · exact Or.inl h
  · exact Or.inr (Fin.ext (congrArg (fun p : Fin 9 => p.val) h))

private def embed : Vertex → AffinePentagons.Vertex Line Point
  | .core l i => .core i l
  | .outside i p => .outside i p

private def restore : AffinePentagons.Vertex Line Point → Vertex
  | .core i l => .core l i
  | .outside i p => .outside i p

private theorem leftInv (v : Vertex) : restore (embed v) = v := by cases v <;> rfl

private theorem embed_ne {u v : Vertex} (h : u ≠ v) : embed u ≠ embed v := by
  intro eq
  apply h
  simpa only [leftInv] using congrArg restore eq

private theorem map_edge {u v : Vertex} (h : Adj u v) :
    AffinePentagons.Adj Inc (embed u) (embed v) := by
  cases u with
  | core l i =>
    cases v with
    | core m j =>
      have walk : AffinePentagons.Step i j := of_decide_eq_true h.2
      have loop : ∀ k : Pos, ¬ AffinePentagons.Step k k := by decide
      have ne : i ≠ j := by
        intro eq
        subst j
        exact loop i walk
      exact ⟨h.1, ne, walk⟩
    | outside j p => exact h
  | outside i p =>
    cases v with
    | core l j => exact ⟨h.1.symm, h.2⟩
    | outside j r => exact h

theorem no_triangle {a b c : Vertex} (ab : Adj a b) (bc : Adj b c) (ca : Adj c a) : False :=
  AffinePentagons.noTriangle (map_edge ab) (map_edge bc) (map_edge ca)

theorem no_square {a b c d : Vertex} (w : AffinePentagons.Square Adj a b c d) : False :=
  AffinePentagons.noSquare linear
    (a := embed a) (b := embed b) (c := embed c) (d := embed d)
    ⟨map_edge w.ab, map_edge w.bc, map_edge w.cd, map_edge w.da, embed_ne w.ac, embed_ne w.bd⟩

private theorem restore_core {v : Vertex} {l : Line} {i : Pos}
    (eq : embed v = .core i l) : v = .core l i := by
  calc
    v = restore (embed v) := (leftInv v).symm
    _ = .core l i := congrArg restore eq

theorem pentagon_on_one_line {a b c d e : Vertex} (w : AffinePentagons.Pentagon Adj a b c d e) :
    ∃ (l : Line) (i j k s t : Pos), a = .core l i ∧ b = .core l j ∧ c = .core l k ∧
      d = .core l s ∧ e = .core l t ∧ AffinePentagons.Pentagon AffinePentagons.Step i j k s t := by
  have mapped : AffinePentagons.Pentagon (AffinePentagons.Adj Inc)
      (embed a) (embed b) (embed c) (embed d) (embed e) :=
    ⟨map_edge w.ab, map_edge w.bc, map_edge w.cd, map_edge w.de, map_edge w.ea,
      embed_ne w.eb, embed_ne w.ac, embed_ne w.bd, embed_ne w.ce, embed_ne w.da⟩
  obtain ⟨l, i, j, k, s, t, ha, hb, hc, hd, he, pattern⟩ := AffinePentagons.pentagonOnOneLine mapped
  exact ⟨l, i, j, k, s, t, restore_core ha, restore_core hb, restore_core hc,
    restore_core hd, restore_core he, pattern⟩

structure Cycle5 where
  a : Vertex
  b : Vertex
  c : Vertex
  d : Vertex
  e : Vertex
  cycle : AffinePentagons.Pentagon Adj a b c d e

def Cycle5.uses (c : Cycle5) (v : Vertex) : Prop :=
  v = c.a ∨ v = c.b ∨ v = c.c ∨ v = c.d ∨ v = c.e

private def vertexLine : Vertex → Line
  | .core l _ => l
  | .outside _ _ => 0

def Cycle5.owner (c : Cycle5) : Line := vertexLine c.a

private theorem covers_positions : ∀ i j k s t : Pos,
    AffinePentagons.Step i j → AffinePentagons.Step j k → AffinePentagons.Step k s →
    AffinePentagons.Step s t → AffinePentagons.Step t i →
    t ≠ j → i ≠ k → j ≠ s → k ≠ t → s ≠ i →
    ∀ p : Pos, p = i ∨ p = j ∨ p = k ∨ p = s ∨ p = t := by decide

theorem cycle_support (c : Cycle5) (v : Vertex) :
    c.uses v ↔ ∃ i : Pos, v = .core c.owner i := by
  obtain ⟨l, i, j, k, s, t, ha, hb, hc, hd, he, w⟩ := pentagon_on_one_line c.cycle
  have owner : c.owner = l := congrArg vertexLine ha
  rw [owner, Cycle5.uses, ha, hb, hc, hd, he]
  constructor
  · rintro (h | h | h | h | h)
    · exact ⟨i, h⟩
    · exact ⟨j, h⟩
    · exact ⟨k, h⟩
    · exact ⟨s, h⟩
    · exact ⟨t, h⟩
  · rintro ⟨p, rfl⟩
    rcases covers_positions i j k s t w.ab w.bc w.cd w.de w.ea
      w.eb w.ac w.bd w.ce w.da p with h | h | h | h | h <;> simp [h]

private def position : Vertex → Pos
  | .core _ i => i
  | .outside i _ => i

private theorem core_ne (l : Line) {i j : Pos} (h : i ≠ j) :
    Vertex.core l i ≠ .core l j := fun eq => h (congrArg position eq)

/-- The marked cycle follows positions 0,1,2,3,4 on a single affine line. -/
def marked (l : Line) : Cycle5 where
  a := .core l 0
  b := .core l 1
  c := .core l 2
  d := .core l 3
  e := .core l 4
  cycle := ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩,
    ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, core_ne l (by decide), core_ne l (by decide),
    core_ne l (by decide), core_ne l (by decide), core_ne l (by decide)⟩

theorem girth_five :
    (∀ a b c : Vertex, Adj a b → Adj b c → Adj c a → False) ∧
    (∀ a b c d : Vertex, ¬ AffinePentagons.Square Adj a b c d) ∧
    ∃ a b c d e : Vertex, AffinePentagons.Pentagon Adj a b c d e :=
  ⟨fun _ _ _ => no_triangle, fun _ _ _ _ => no_square,
    ⟨_, _, _, _, _, (marked 0).cycle⟩⟩

def VertexDisjoint (c d : Cycle5) : Prop := ∀ v, c.uses v → d.uses v → False

def Anticomplete (c d : Cycle5) : Prop :=
  ∀ u v, c.uses u → d.uses v → u ≠ v ∧ ¬ Adj u v

private theorem owners_nodup (P : List Cycle5) (h : P.Pairwise VertexDisjoint) :
    (P.map Cycle5.owner).Nodup := by
  induction P with
  | nil => exact .nil
  | cons c cs ih =>
    obtain ⟨apart, tail⟩ := List.pairwise_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_, ih tail⟩
    intro mem
    obtain ⟨d, hd, eq⟩ := List.mem_map.mp mem
    have uc : c.uses (.core c.owner 0) := (cycle_support c _).mpr ⟨0, rfl⟩
    have ud : d.uses (.core c.owner 0) := (cycle_support d _).mpr ⟨0, by rw [eq]⟩
    exact apart d hd _ uc ud

theorem disjoint_packing_le_nine (P : List Cycle5) (h : P.Pairwise VertexDisjoint) :
    P.length ≤ 9 := by
  have allLines : ∀ l : Line, l ∈ lines := by decide
  have sub : P.map Cycle5.owner ⊆ lines := fun {l} _ => allLines l
  have bound := (owners_nodup P h).length_le_of_subset sub
  change P.length ≤ lines.length
  simpa only [List.length_map] using bound

private theorem marked_apart {l m : Line} (different : l ≠ m) :
    Anticomplete (marked l) (marked m) := by
  intro u v hu hv
  obtain ⟨i, rfl⟩ := (cycle_support (marked l) u).mp hu
  obtain ⟨j, rfl⟩ := (cycle_support (marked m) v).mp hv
  exact ⟨fun eq => different (congrArg vertexLine eq), fun edge => different edge.1⟩

/-- The marked family attains nine even for anticomplete packings.
The upper bound already holds with vertex-disjointness alone. -/
theorem packing_number_nine :
    (∀ P : List Cycle5, P.Pairwise VertexDisjoint → P.length ≤ 9) ∧
    (lines.map marked).Pairwise Anticomplete ∧ (lines.map marked).length = 9 := by
  have distinct : lines.Pairwise (fun l m => l ≠ m) := by decide
  exact ⟨disjoint_packing_le_nine, List.pairwise_map.mpr (distinct.imp (fun h => marked_apart h)),
    by decide⟩

#print axioms Erdos159Affine75Geometry.girth_five
#print axioms Erdos159Affine75Geometry.pentagon_on_one_line
#print axioms Erdos159Affine75Geometry.cycle_support
#print axioms Erdos159Affine75Geometry.disjoint_packing_le_nine
#print axioms Erdos159Affine75Geometry.packing_number_nine

end Erdos159Affine75Geometry
