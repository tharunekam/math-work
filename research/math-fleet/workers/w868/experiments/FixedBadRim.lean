import Mathlib
import W868Draft.HistoryEdgeLists

/-! # A fixed labelled rim obstructing every countable vertex palette. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000

namespace W868.HistoryEdgeLists

open SimpleGraph

/-- One row codes a sequence of partial, labelled rows by prefixing a finite word. -/
private abbrev Row := List ℕ → ℕ

private noncomputable def encodeRows (D : Set ℕ) (r : ℕ → Row) : Row := by
  classical
  exact fun s => match s with
    | n :: 0 :: _ => if n ∈ D then 1 else 0
    | n :: (_+1) :: t => r n t
    | _ => 0

private def liveRow (y : Row) (n : ℕ) : Prop := y [n,0] = 1

private def readRow (y : Row) (n : ℕ) : Row := fun t => y (n :: 1 :: t)

private noncomputable def lookup (x y : Row) : ℕ := by
  classical
  exact if h : ∃ n, liveRow y n ∧ readRow y n = x then Nat.find h else 0

/-- A row storing one representative of every used colour defeats its own colour
after it is itself coloured. The lookup is oriented; the outer shift fixes this orientation. -/
private theorem shared_lookup (paint : Row → ℕ) :
    ∃ x y : Row, paint x = lookup x y ∧ paint y = lookup x y := by
  classical
  let D := Set.range paint
  let rep (n : ℕ) : Row := if h : n ∈ D then h.choose else fun _ => 0
  have val {n : ℕ} (hn : n ∈ D) : paint (rep n) = n := by
    simpa only [rep,dif_pos hn] using hn.choose_spec
  let y := encodeRows D rep
  have alive (n : ℕ) : liveRow y n ↔ n ∈ D := by
    by_cases hn : n ∈ D <;> simp [liveRow,y,encodeRows,hn]
  have readAt (n : ℕ) : readRow y n = rep n := by
    funext s
    rfl
  let i := paint y
  have inside : i ∈ D := ⟨y,rfl⟩
  let x := rep i
  have someRow : ∃ n, liveRow y n ∧ readRow y n = x :=
    ⟨i,(alive i).mpr inside,readAt i⟩
  obtain ⟨present, hit⟩ := Nat.find_spec someRow
  have equal : rep (Nat.find someRow) = rep i := (readAt _).symm.trans hit
  have found : Nat.find someRow = i :=
    (val ((alive _).mp present)).symm.trans ((congrArg paint equal).trans (val inside))
  have code : lookup x y = i := by simpa only [lookup,dif_pos someRow] using found
  exact ⟨x,y,(val inside).trans code.symm,code.symm⟩

private abbrev OrderPoints (K : Type) := LinearExtension (Set (Set K))

private abbrev Arc (K : Type) := {p : OrderPoints K × OrderPoints K // p.1 < p.2}

private theorem same_shift (K : Type) (col : Arc K → K) :
    ∃ x y : Arc K, x.val.2 = y.val.1 ∧ col x = col y := by
  classical
  by_contra none
  let outgoing (i : OrderPoints K) : Set K :=
    {k | ∃ j : OrderPoints K, ∃ h : i < j, col ⟨(i,j),h⟩ = k}
  have diff {i j : OrderPoints K} (ij : i < j) : outgoing i ≠ outgoing j := by
    intro equal
    let x : Arc K := ⟨(i,j),ij⟩
    have left : col x ∈ outgoing i := ⟨j,ij,rfl⟩
    have right : col x ∈ outgoing j := equal ▸ left
    obtain ⟨k,jk,answer⟩ := right
    exact none ⟨x,⟨(j,k),jk⟩,rfl,answer.symm⟩
  have inject : Function.Injective outgoing := by
    intro i j eq
    rcases lt_trichotomy i j with ij | same | ji
    · exact (diff ij eq).elim
    · exact same
    · exact (diff ji eq.symm).elim
  exact Function.cantor_injective outgoing inject

private abbrev K := Row → ℕ
private abbrev RVertex := Arc K × Row

private noncomputable def rim : SimpleGraph RVertex where
  Adj x y := x.1.val.2 = y.1.val.1 ∨ y.1.val.2 = x.1.val.1
  symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
  loopless := ⟨fun x h => h.elim (fun e => x.1.property.ne e.symm) (fun e => x.1.property.ne e.symm)⟩

private theorem rim_free : rim.CliqueFree 3 := by
  classical
  intro s triangle
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp triangle
  have hx := x.1.property
  have hy := y.1.property
  have hz := z.1.property
  change x.1.val.1 < x.1.val.2 at hx
  change y.1.val.1 < y.1.val.2 at hy
  change z.1.val.1 < z.1.val.2 at hz
  rcases xy with xy | xy <;> rcases xz with xz | xz <;> rcases yz with yz | yz <;> order

private noncomputable def rimLabel (x y : RVertex) : ℕ :=
  if x.1.val.1 < y.1.val.1 then lookup x.2 y.2
  else if y.1.val.1 < x.1.val.1 then lookup y.2 x.2 else 0

private theorem rim_sym (x y : RVertex) : rimLabel x y = rimLabel y x := by
  rcases lt_trichotomy x.1.val.1 y.1.val.1 with h | h | h
  · simp [rimLabel,h,not_lt_of_gt h]
  · simp [rimLabel,h]
  · simp [rimLabel,h,not_lt_of_gt h]

private theorem rim_hard (paint : RVertex → ℕ) : ¬ Adapted rim rimLabel paint := by
  intro ok
  let row (v : Arc K) : K := fun i => paint (v,i)
  obtain ⟨u,v,join,equal⟩ := same_shift K row
  have lt : u.val.1 < v.val.1 := join ▸ u.property
  obtain ⟨x,y,left,right⟩ := shared_lookup (row u)
  have adj : rim.Adj (u,x) (v,y) := Or.inl join
  have label : rimLabel (u,x) (v,y) = lookup x y := if_pos lt
  exact ok (u,x) (v,y) adj (left.trans label.symm)
    (((congrFun equal y).symm.trans right).trans label.symm)

/-- A fixed triangle-free graph and symmetric natural edge labelling where no
adapted natural vertex assignment exists. No set-theoretic hypothesis is used. -/
theorem exists_fixed_bad_rim :
    ∃ (T : Type) (G : SimpleGraph T) (q : T → T → ℕ), Nonempty T ∧ G.CliqueFree 3 ∧
      (∀ x y, q x y = q y x) ∧ ∀ a, ¬ Adapted G q a := by
  have point : Nonempty RVertex := by
    obtain ⟨x,y,_,_⟩ := same_shift K (fun _ _ => 0)
    exact ⟨x,fun _ => 0⟩
  exact ⟨RVertex,rim,rimLabel,point,rim_free,rim_sym,rim_hard⟩

end W868.HistoryEdgeLists

#print axioms W868.HistoryEdgeLists.exists_fixed_bad_rim
