import CubeSatAxes

/-!
A semantic bridge for the finite no-two / empty-incidence CNFs.
The auxiliary variable of a face is its computed empty-face flag.
Numeric edge slots use the axis-major convention of CubeSatQ4.
-/

namespace MathFleet.W58.NoTwoIncidenceCNF

open Std.Sat

structure Square where
  first : Nat
  second : Nat
  base : Nat
  deriving DecidableEq, Inhabited

def squares (n : Nat) : List Square :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    (List.range (2^n)).flatMap fun x =>
      if CubeSat.legal n i j x then [⟨i, j, x⟩] else []

def squareAt (n f : Nat) : Square := ((squares n)[f]?).getD default

def edgeSlots (n : Nat) (q : Square) : List Nat :=
  CubeSat.face n q.first q.second q.base

def corners (q : Square) : List Nat :=
  [q.base, q.base + 2^q.first, q.base + 2^q.second,
    q.base + 2^q.first + 2^q.second]

def bitValue (b : Bool) : Nat := if b then 1 else 0

def faceCount (n : Nat) (kept : Nat → Bool) (f : Nat) : Nat :=
  ((edgeSlots n (squareAt n f)).map fun e => bitValue (kept e)).sum

def emptyFlag (n : Nat) (kept : Nat → Bool) (f : Nat) : Bool :=
  (edgeSlots n (squareAt n f)).all fun e => !(kept e)

def Allowed (k : Nat) : Prop := k = 0 ∨ k = 1 ∨ k = 3

def AllowedFaces (n : Nat) (kept : Nat → Bool) : Prop :=
  ∀ f < (squares n).length, Allowed (faceCount n kept f)

def emptyIncidence (n : Nat) (kept : Nat → Bool) (x : Nat) : Finset Nat :=
  (Finset.range (squares n).length).filter fun f =>
    x ∈ corners (squareAt n f) ∧ emptyFlag n kept f = true

def IncidenceAtMostTwo (n : Nat) (kept : Nat → Bool) : Prop :=
  ∀ x < 2^n, (emptyIncidence n kept x).card ≤ 2

def Prescribed (n : Nat) (kept : Nat → Bool) (selected : List Nat) : Prop :=
  ∀ f ∈ selected, emptyFlag n kept f = true

def pattern (m : Fin 16) : List Bool :=
  [m.val.testBit 0, m.val.testBit 1, m.val.testBit 2, m.val.testBit 3]

def forbidden (m : Fin 16) : Bool :=
  decide (((pattern m).map bitValue).sum = 2 ∨
    ((pattern m).map bitValue).sum = 4)

inductive Slot where
  | edge (e : Nat)
  | empty (f : Nat)
  deriving DecidableEq, Inhabited

def Slot.value (n : Nat) (kept : Nat → Bool) : Slot → Bool
  | .edge e => kept e
  | .empty f => emptyFlag n kept f

inductive Rule where
  | forbid (f : Nat) (m : Fin 16)
  | emptyEdge (f e : Nat)
  | emptyBack (f : Nat)
  | triple (x f g h : Nat)
  | selected (f : Nat)
  deriving Inhabited

def Rule.clause (n : Nat) : Rule → List (Slot × Bool)
  | .forbid f m =>
      ((edgeSlots n (squareAt n f)).zip (pattern m)).map fun p =>
        (.edge p.1, !p.2)
  | .emptyEdge f e => [(.empty f, false), (.edge e, false)]
  | .emptyBack f =>
      [(.empty f, true)] ++
        (edgeSlots n (squareAt n f)).map fun e => (.edge e, true)
  | .triple _ f g h => [(.empty f, false), (.empty g, false), (.empty h, false)]
  | .selected f => [(.empty f, true)]

def Rule.legalAt (n : Nat) (selected : List Nat) : Rule → Bool
  | .forbid f m => decide (f < (squares n).length) && forbidden m
  | .emptyEdge f e =>
      decide (f < (squares n).length ∧ e ∈ edgeSlots n (squareAt n f))
  | .emptyBack f => decide (f < (squares n).length)
  | .triple x f g h =>
      decide (x < 2^n ∧ f < g ∧ g < h ∧ h < (squares n).length ∧
        x ∈ corners (squareAt n f) ∧ x ∈ corners (squareAt n g) ∧
        x ∈ corners (squareAt n h))
  | .selected f => decide (f ∈ selected)

private theorem forbid_values (a b c d : Bool) (m : Fin 16)
    (ha : Allowed (bitValue a + bitValue b + bitValue c + bitValue d))
    (hm : forbidden m = true) :
    ([(a, !m.val.testBit 0), (b, !m.val.testBit 1),
      (c, !m.val.testBit 2), (d, !m.val.testBit 3)].any fun p => p.1 == p.2) = true := by
  unfold Allowed at ha
  revert a b c d m
  decide +kernel

private theorem back_values (a b c d : Bool) :
    (([!a, !b, !c, !d].all id) || a || b || c || d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem no_empty_triple (n : Nat) (kept : Nat → Bool)
    (hi : IncidenceAtMostTwo n kept) {x f g h : Nat}
    (hx : x < 2^n) (hfg : f < g) (hgh : g < h) (hh : h < (squares n).length)
    (hxf : x ∈ corners (squareAt n f)) (hxg : x ∈ corners (squareAt n g))
    (hxh : x ∈ corners (squareAt n h)) :
    ¬ (emptyFlag n kept f = true ∧ emptyFlag n kept g = true ∧
      emptyFlag n kept h = true) := by
  rintro ⟨hf0, hg0, hh0⟩
  have hf : f < (squares n).length := lt_trans hfg (lt_trans hgh hh)
  have hg : g < (squares n).length := lt_trans hgh hh
  have hsub : ({f, g, h} : Finset Nat) ⊆ emptyIncidence n kept x := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf, hxf, hf0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hg, hxg, hg0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, hxh, hh0⟩
  have hc : ({f, g, h} : Finset Nat).card = 3 := by
    simp [ne_of_lt hfg, ne_of_lt hgh, ne_of_lt (lt_trans hfg hgh)]
  have hle := Finset.card_le_card hsub
  have hbound := hi x hx
  omega

theorem rule_holds (n : Nat) (selected : List Nat) (kept : Nat → Bool)
    (ha : AllowedFaces n kept) (hi : IncidenceAtMostTwo n kept)
    (hp : Prescribed n kept selected) (r : Rule) (hr : r.legalAt n selected = true) :
    ((r.clause n).any fun l => l.1.value n kept == l.2) = true := by
  cases r with
  | forbid f m =>
      obtain ⟨hf, hm⟩ := Bool.and_eq_true_iff.mp hr
      have hcount := ha f (of_decide_eq_true hf)
      let q := squareAt n f
      have hv := forbid_values
        (kept (CubeSat.edge n q.first q.base))
        (kept (CubeSat.edge n q.second q.base))
        (kept (CubeSat.edge n q.second (q.base + 2^q.first)))
        (kept (CubeSat.edge n q.first (q.base + 2^q.second))) m
        (by simpa [faceCount, edgeSlots, CubeSat.face, q, Nat.add_assoc] using hcount) hm
      simpa [Rule.clause, Slot.value, edgeSlots, CubeSat.face, pattern, q] using hv
  | emptyEdge f e =>
      have he : e ∈ edgeSlots n (squareAt n f) := (of_decide_eq_true hr).2
      cases hz : emptyFlag n kept f with
      | false => simp [Rule.clause, Slot.value, hz]
      | true =>
          have hb := List.all_eq_true.mp hz e he
          have hk : kept e = false := by
            cases h : kept e <;> simp_all
          simp [Rule.clause, Slot.value, hz, hk]
  | emptyBack f =>
      let q := squareAt n f
      have hv := back_values
        (kept (CubeSat.edge n q.first q.base))
        (kept (CubeSat.edge n q.second q.base))
        (kept (CubeSat.edge n q.second (q.base + 2^q.first)))
        (kept (CubeSat.edge n q.first (q.base + 2^q.second)))
      simpa [Rule.clause, Slot.value, emptyFlag, edgeSlots, CubeSat.face, q,
        Bool.or_assoc] using hv
  | triple x f g h =>
      obtain ⟨hx, hfg, hgh, hh, hxf, hxg, hxh⟩ := of_decide_eq_true hr
      have hn := no_empty_triple n kept hi hx hfg hgh hh hxf hxg hxh
      cases hf : emptyFlag n kept f <;>
        cases hg : emptyFlag n kept g <;>
        cases hh0 : emptyFlag n kept h <;>
        simp_all [Rule.clause, Slot.value]
  | selected f =>
      have hf := hp f (of_decide_eq_true hr)
      simp [Rule.clause, Slot.value, hf]

def rules (n : Nat) (selected : List Nat) : List Rule :=
  let fs := List.range (squares n).length
  let localRules := fs.flatMap fun f =>
    ((List.finRange 16).filter forbidden).map (Rule.forbid f) ++
      (edgeSlots n (squareAt n f)).map (Rule.emptyEdge f) ++ [Rule.emptyBack f]
  let tripleRules := (List.range (2^n)).flatMap fun x =>
    let incident := fs.filter fun f => decide (x ∈ corners (squareAt n f))
    incident.flatMap fun f => incident.flatMap fun g =>
      (incident.filter fun h => decide (f < g ∧ g < h)).map fun h => Rule.triple x f g h
  localRules ++ tripleRules ++ selected.map Rule.selected

def number (n : Nat) : Slot → Nat
  | .edge e => e
  | .empty f => CubeSat.edges n + f

def inverseSlot (n i : Nat) : Slot :=
  if i < CubeSat.edges n then .edge i else .empty (i - CubeSat.edges n)

def literal (n : Nat) (l : Slot × Bool) : Nat × Bool := (number n l.1, l.2)

def cnf (n : Nat) (selected : List Nat) : CNF Nat :=
  ⟨((rules n selected).map fun r => (r.clause n).map (literal n)).toArray⟩

def layoutOK (n : Nat) (selected : List Nat) : Bool :=
  (rules n selected).all fun r =>
    r.legalAt n selected && (r.clause n).all fun l =>
      decide (inverseSlot n (number n l.1) = l.1)

theorem satisfying_extension (n : Nat) (selected : List Nat) (kept : Nat → Bool)
    (ha : AllowedFaces n kept) (hi : IncidenceAtMostTwo n kept)
    (hp : Prescribed n kept selected) (hl : layoutOK n selected = true) :
    ∃ v, (cnf n selected).eval v = true := by
  let v : Nat → Bool := fun i => (inverseSlot n i).value n kept
  refine ⟨v, ?_⟩
  apply (Array.all_eq_true_iff_forall_mem (xs := (cnf n selected).clauses)
    (p := fun c : CNF.Clause Nat => CNF.Clause.eval v c)).mpr
  intro c hc
  obtain ⟨r, hr, rfl⟩ :
      ∃ r ∈ rules n selected, (r.clause n).map (literal n) = c := by
    simpa [cnf] using hc
  have hrow := List.all_eq_true.mp hl r hr
  obtain ⟨hrule, hslots⟩ := Bool.and_eq_true_iff.mp hrow
  obtain ⟨l, hlit, hv⟩ :=
    List.any_eq_true.mp (rule_holds n selected kept ha hi hp r hrule)
  have hslot : inverseSlot n (number n l.1) = l.1 :=
    of_decide_eq_true (List.all_eq_true.mp hslots l hlit)
  apply List.any_eq_true.mpr
  refine ⟨literal n l, List.mem_map.mpr ⟨l, hlit, rfl⟩, ?_⟩
  simpa [literal, v, hslot] using hv

theorem impossible_of_unsat (n : Nat) (selected : List Nat)
    (hl : layoutOK n selected = true) (hu : (cnf n selected).Unsat)
    (kept : Nat → Bool) (ha : AllowedFaces n kept)
    (hi : IncidenceAtMostTwo n kept) (hp : Prescribed n kept selected) : False := by
  obtain ⟨v, hv⟩ := satisfying_extension n selected kept ha hi hp hl
  have hf := hu v
  rw [hv] at hf
  contradiction

/-! The following readback uses actual SimpleGraph adjacency on Boolean cubes.
Only the finite numeric endpoint layout needs a dimension-specific check. -/

def edgeEndpoints (n e : Nat) : Nat × Nat :=
  let block := 2^(n-1)
  let i := e / block
  let t := e % block
  let x := t % 2^i + (t / 2^i) * 2^(i+1)
  (x, x + 2^i)

def squareEndpoints (q : Square) : List (Nat × Nat) :=
  [(q.base, q.base + 2^q.first),
    (q.base, q.base + 2^q.second),
    (q.base + 2^q.first, q.base + 2^q.first + 2^q.second),
    (q.base + 2^q.second, q.base + 2^q.first + 2^q.second)]

def geometryOK (n : Nat) : Bool :=
  (List.range (squares n).length).all fun f =>
    decide ((edgeSlots n (squareAt n f)).map (edgeEndpoints n) =
      squareEndpoints (squareAt n f))

abbrev Cube (n : Nat) := Fin n → Bool

def vertex (n x : Nat) : Cube n := fun i => x.testBit i.val

noncomputable def retained {n : Nat} (H : SimpleGraph (Cube n)) (e : Nat) : Bool := by
  classical
  exact decide (H.Adj (vertex n (edgeEndpoints n e).1) (vertex n (edgeEndpoints n e).2))

noncomputable def graphFlags {n : Nat} (H : SimpleGraph (Cube n)) (f : Nat) : List Bool := by
  classical
  exact (squareEndpoints (squareAt n f)).map fun p =>
    decide (H.Adj (vertex n p.1) (vertex n p.2))

noncomputable def graphEmpty {n : Nat} (H : SimpleGraph (Cube n)) (f : Nat) : Bool :=
  (graphFlags H f).all fun b => !b

noncomputable def squareEmpty {n : Nat} (H : SimpleGraph (Cube n)) (q : Square) : Bool := by
  classical
  exact ((squareEndpoints q).map fun p =>
    decide (H.Adj (vertex n p.1) (vertex n p.2))).all fun b => !b

theorem graphEmpty_eq_squareEmpty {n : Nat} (H : SimpleGraph (Cube n)) (f : Nat) :
    graphEmpty H f = squareEmpty H (squareAt n f) := rfl

def GraphAllowed {n : Nat} (H : SimpleGraph (Cube n)) : Prop :=
  ∀ f < (squares n).length, Allowed ((graphFlags H f).map bitValue).sum

noncomputable def graphEmptyIncidence {n : Nat} (H : SimpleGraph (Cube n)) (x : Nat) :
    Finset Nat := by
  classical
  exact (Finset.range (squares n).length).filter fun f =>
    x ∈ corners (squareAt n f) ∧ graphEmpty H f = true

def GraphIncidenceAtMostTwo {n : Nat} (H : SimpleGraph (Cube n)) : Prop :=
  ∀ x < 2^n, (graphEmptyIncidence H x).card ≤ 2

theorem retained_face {n : Nat} (H : SimpleGraph (Cube n))
    (hg : geometryOK n = true) {f : Nat} (hf : f < (squares n).length) :
    (edgeSlots n (squareAt n f)).map (retained H) = graphFlags H f := by
  classical
  have he := of_decide_eq_true
    (List.all_eq_true.mp hg f (List.mem_range.mpr hf))
  have hm := congrArg (List.map (fun p : Nat × Nat =>
    decide (H.Adj (vertex n p.1) (vertex n p.2)))) he
  change (edgeSlots n (squareAt n f)).map (fun e => decide
      (H.Adj (vertex n (edgeEndpoints n e).1) (vertex n (edgeEndpoints n e).2))) =
    (squareEndpoints (squareAt n f)).map (fun p =>
      decide (H.Adj (vertex n p.1) (vertex n p.2)))
  simpa only [List.map_map, Function.comp_def] using hm

theorem retained_count {n : Nat} (H : SimpleGraph (Cube n))
    (hg : geometryOK n = true) {f : Nat} (hf : f < (squares n).length) :
    faceCount n (retained H) f = ((graphFlags H f).map bitValue).sum := by
  simpa only [faceCount, List.map_map, Function.comp_def] using
    congrArg (fun bs : List Bool => (bs.map bitValue).sum) (retained_face H hg hf)

theorem retained_empty {n : Nat} (H : SimpleGraph (Cube n))
    (hg : geometryOK n = true) {f : Nat} (hf : f < (squares n).length) :
    emptyFlag n (retained H) f = graphEmpty H f := by
  simpa only [emptyFlag, graphEmpty, List.all_map, Function.comp_def] using
    congrArg (fun bs : List Bool => bs.all fun b => !b) (retained_face H hg hf)

theorem retained_incidence {n : Nat} (H : SimpleGraph (Cube n))
    (hg : geometryOK n = true) (x : Nat) :
    emptyIncidence n (retained H) x = graphEmptyIncidence H x := by
  classical
  apply Finset.filter_congr
  intro f hf
  rw [retained_empty H hg (Finset.mem_range.mp hf)]

theorem graph_satisfying_extension {n : Nat} (H : SimpleGraph (Cube n))
    (selected : List Nat) (hl : layoutOK n selected = true)
    (hg : geometryOK n = true)
    (hb : ∀ f ∈ selected, f < (squares n).length)
    (ha : GraphAllowed H) (hi : GraphIncidenceAtMostTwo H)
    (hp : ∀ f ∈ selected, graphEmpty H f = true) :
    ∃ v, (cnf n selected).eval v = true := by
  apply satisfying_extension n selected (retained H) _ _ _ hl
  · intro f hf
    rw [retained_count H hg hf]
    exact ha f hf
  · intro x hx
    rw [retained_incidence H hg x]
    exact hi x hx
  · intro f hf
    rw [retained_empty H hg (hb f hf)]
    exact hp f hf

theorem graph_impossible_of_unsat {n : Nat} (H : SimpleGraph (Cube n))
    (selected : List Nat) (hl : layoutOK n selected = true)
    (hg : geometryOK n = true)
    (hb : ∀ f ∈ selected, f < (squares n).length)
    (hu : (cnf n selected).Unsat) (ha : GraphAllowed H)
    (hi : GraphIncidenceAtMostTwo H)
    (hp : ∀ f ∈ selected, graphEmpty H f = true) : False := by
  obtain ⟨v, hv⟩ := graph_satisfying_extension H selected hl hg hb ha hi hp
  have hf := hu v
  rw [hv] at hf
  contradiction

#print axioms no_empty_triple
#print axioms satisfying_extension
#print axioms graph_satisfying_extension

end MathFleet.W58.NoTwoIncidenceCNF
