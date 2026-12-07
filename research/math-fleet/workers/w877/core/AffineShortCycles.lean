import Std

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
