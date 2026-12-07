prelude
import SquareStar
import ProjectiveFiveRows

/-! Finite gluing of framed squares in a projective line arrangement.

To instantiate the result, an arrangement supplies the eight cyclic rays at
each quadruple vertex, the primitive-edge matching of adjacent good squares,
line covectors for each physical side and diagonal, and straight continuation
through opposite sectors. Four primitive edges in the same direction on a
line read four successors in its cyclic vertex order. For an arrangement of
at least fourteen lines with multiplicity at most four, each line meets at
least five vertices, since each vertex accounts for at most three other lines.
The arrangement also identifies failed moves with exposed sides and reverses
successful moves. The theorem below constructs the entire projective grid
from these local data and invokes the five-row concurrency theorem. -/
namespace FourPointLines.SquarePatch

open Lean.Grind
open CombPacking CombPacking.Move ProjectiveChart ProjectiveFiveRows

universe u v w

def low (i : Fin 4) : Fin 5 := i.castSucc
def high (i : Fin 4) : Fin 5 := i.succ
def endpoint (i : Fin 4) : Bool → Fin 5 | false => low i | true => high i

def cellAt (k : Fin 5) : Fin 4 :=
  if h : k.val < 4 then ⟨k.val,h⟩ else 3
def farSide (k : Fin 5) : Bool := decide (k.val = 4)

private theorem coverIndex : ∀ k : Fin 5, endpoint (cellAt k) (farSide k) = k := by decide
private theorem cases4 : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide

private theorem induction4 {P : Fin 4 → Prop} (base : P 0)
    (advance : ∀ j : Fin 3, P j.castSucc → P j.succ) (i : Fin 4) : P i := by
  rcases cases4 i with rfl | rfl | rfl | rfl
  · exact base
  · exact advance 0 base
  · exact advance 1 (advance 0 base)
  · exact advance 2 (advance 1 (advance 0 base))

def Diamond {F : Type u} (step : Move → F → Option F) : Prop :=
  ∀ f e n ne, step east f = some e → step north f = some n →
    step north e = some ne → step east n = some ne

structure Joins {F : Type u} (step : Move → F → Option F) (cell : Fin 4 → Fin 4 → F) : Prop where
  eastEdge : ∀ i : Fin 3, ∀ j, step east (cell i.castSucc j) = some (cell i.succ j)
  northEdge : ∀ i, ∀ j : Fin 3, step north (cell i j.castSucc) = some (cell i j.succ)

/-- The comb visits the bottom row and then the four vertical teeth. The
diamond fills the nine eastward joins missing on the other three rows. -/
theorem glue_comb {F : Type u} (step : Move → F → Option F) (root : F)
    (square : Diamond step) (allReached : all_cells_reached step root) :
    ∃ cell : Fin 4 → Fin 4 → F, Joins step cell ∧
      ∀ i j, walk step root (address i j) = some (cell i j) := by
  classical
  have find (i j : Fin 4) : ∃ f, walk step root (address i j) = some f := by
    cases h : walk step root (address i j) with
    | none => exact False.elim (allReached i j h)
    | some f => exact ⟨f,rfl⟩
  let cell := fun i j => Classical.choose (find i j)
  have visited (i j : Fin 4) : walk step root (address i j) = some (cell i j) :=
    Classical.choose_spec (find i j)
  have addressN : ∀ i : Fin 4, ∀ j : Fin 3,
      address i j.succ = north :: address i j.castSucc := by decide
  have addressE : ∀ i : Fin 3,
      address i.succ 0 = east :: address i.castSucc 0 := by decide
  have moveN (i : Fin 4) (j : Fin 3) :
      step north (cell i j.castSucc) = some (cell i j.succ) := by
    have h := visited i j.succ
    rw [addressN, walk, visited] at h
    exact h
  have bottom (i : Fin 3) : step east (cell i.castSucc 0) = some (cell i.succ 0) := by
    have h := visited i.succ 0
    rw [addressE, walk, visited] at h
    exact h
  refine ⟨cell,⟨?_,moveN⟩,visited⟩
  intro i j
  apply induction4 (P := fun k => step east (cell i.castSucc k) = some (cell i.succ k)) (bottom i) _ j
  intro k previous
  exact square _ _ _ _ previous (moveN _ k) (moveN _ k)

private def boundary {T : Type u} (edge : Fin 4 → Bool → T) (k : Fin 5) : T :=
  edge (cellAt k) (farSide k)

private theorem boundary_at {T : Type u} (edge : Fin 4 → Bool → T)
    (seam : ∀ i : Fin 3, edge i.castSucc true = edge i.succ false)
    (i : Fin 4) (b : Bool) : boundary edge (endpoint i b) = edge i b := by
  rcases cases4 i with rfl | rfl | rfl | rfl <;> cases b <;>
    first | rfl | exact (seam 0).symm | exact (seam 1).symm | exact (seam 2).symm

private theorem constant4 {T : Type u} (f : Fin 4 → T)
    (seam : ∀ i : Fin 3, f i.castSucc = f i.succ) (i : Fin 4) : f i = f 0 :=
  induction4 (P := fun j => f j = f 0) rfl (fun j ih => (seam j).symm.trans ih) i

/-- Read the side of a straight strip in an oriented cyclic arrangement
line. Its first mark sets the origin of the cyclic vertex numbering. Each
primitive side goes to the next vertex or wraps from the last to the first. -/
def LineTrace {K : Type v} [Field K] (marks : Fin 5 → Triple K) : Prop :=
  ∃ length : Nat, 5 ≤ length ∧ ∃ vertices : Fin length → Triple K,
    (∀ i j, i ≠ j → cross (vertices i) (vertices j) ≠ origin) ∧
    ∃ pos : Fin 5 → Fin length, (∀ i, marks i = vertices (pos i)) ∧
      (pos 0).val = 0 ∧ ∀ j : Fin 4,
        (pos j.succ).val = (pos j.castSucc).val + 1 ∨
          ((pos j.castSucc).val + 1 = length ∧ (pos j.succ).val = 0)

/-- With five or more vertices on the cycle, four primitive forward edges
have five different endpoints, including both ends of the strip. -/
theorem trace_separates {K : Type v} [Field K] {marks : Fin 5 → Triple K}
    (trace : LineTrace marks) (i j : Fin 5) (different : i ≠ j) :
    cross (marks i) (marks j) ≠ origin := by
  obtain ⟨m,hm,v,simple,pos,ordered,start,advance⟩ := trace
  have advanceIndex (k : Fin 4) (h : (pos k.castSucc).val = k.val) :
      (pos k.succ).val = k.val+1 := by
    rcases advance k with forward | ⟨wrap,_⟩
    · omega
    · omega
  have h1 := advanceIndex 0 start
  have h2 := advanceIndex 1 h1
  have h3 := advanceIndex 2 h2
  have h4 := advanceIndex 3 h3
  have position (k : Fin 5) : (pos k).val = k.val := by
    have cases5 : ∀ t : Fin 5, t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by decide
    rcases cases5 k with rfl | rfl | rfl | rfl | rfl
    · exact start
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  rw [ordered i,ordered j]
  apply simple
  intro equal
  exact different (Fin.ext ((position i).symm.trans ((congrArg Fin.val equal).trans (position j))))

structure Lines (F : Type u) (K : Type v) where
  row : F → Bool → Triple K
  col : F → Bool → Triple K
  rising : F → Triple K
  falling : F → Triple K

def corner {F : Type u} {K : Type v} [Field K] (l : Lines F K)
    (f : F) (x y : Bool) : Triple K := cross (l.row f y) (l.col f x)

/-- A label is a fixed homogeneous covector for its physical line. Agreement
of diagonal labels refers only to two opposed corners about one vertex in
a completed four-cell block. The strip hypotheses are one-dimensional. -/
structure Realization {F : Type u} {K : Type v} [Field K]
    (step : Move → F → Option F) (l : Lines F K) : Prop where
  eastLines : ∀ f g, step east f = some g →
    (∀ b, l.row f b = l.row g b) ∧ l.col f true = l.col g false
  northLines : ∀ f g, step north f = some g →
    (∀ b, l.col f b = l.col g b) ∧ l.row f true = l.row g false
  risingLine : ∀ f, l.rising f ≠ origin ∧
    ∀ b, evaluate (l.rising f) (corner l f b b) = 0
  fallingLine : ∀ f, l.falling f ≠ origin ∧
    ∀ b, evaluate (l.falling f) (corner l f b (!b)) = 0
  opposite : ∀ f e n ne, step east f = some e → step north f = some n →
    step north e = some ne → step east n = some ne →
    l.rising f = l.rising ne ∧ l.falling e = l.falling n
  eastTrace : ∀ (strip : Fin 4 → F),
    (∀ i : Fin 3, step east (strip i.castSucc) = some (strip i.succ)) →
    ∀ side, LineTrace (fun k => corner l (strip (cellAt k)) (farSide k) side)
  northTrace : ∀ (strip : Fin 4 → F),
    (∀ j : Fin 3, step north (strip j.castSucc) = some (strip j.succ)) →
    ∀ side, LineTrace (fun k => corner l (strip (cellAt k)) side (farSide k))

private theorem common_line {K : Type v} [Field K] (line p q r : Triple K)
    (hn : line ≠ origin) (hp : evaluate line p = 0) (hq : evaluate line q = 0)
    (hr : evaluate line r = 0) : determinant p q r = 0 := by
  have recon : scale (determinant p q r) line =
      ⟨evaluate line p*(cross q r).x + evaluate line q*(cross r p).x + evaluate line r*(cross p q).x,
       evaluate line p*(cross q r).y + evaluate line q*(cross r p).y + evaluate line r*(cross p q).y,
       evaluate line p*(cross q r).z + evaluate line q*(cross r p).z + evaluate line r*(cross p q).z⟩ := by
    apply FourPointLines.UnitAxisChart.triple_ext <;> dsimp [scale, determinant, evaluate, cross] <;> grind
  rw [hp,hq,hr] at recon
  by_cases h : determinant p q r = 0
  · exact h
  · exfalso
    apply hn
    have hi := Field.inv_mul_cancel h
    have zero (x : K) (hx : determinant p q r*x = 0) : x = 0 := by
      calc
        x = (Inv.inv (determinant p q r) * determinant p q r)*x := by rw [hi, Semiring.one_mul]
        _ = Inv.inv (determinant p q r) * (determinant p q r*x) := Semiring.mul_assoc _ _ _
        _ = 0 := by rw [hx, Semiring.mul_zero]
    apply FourPointLines.UnitAxisChart.triple_ext
    · apply zero
      simpa only [scale, Semiring.zero_mul, Semiring.add_zero] using congrArg Triple.x recon
    · apply zero
      simpa only [scale, Semiring.zero_mul, Semiring.add_zero] using congrArg Triple.y recon
    · apply zero
      simpa only [scale, Semiring.zero_mul, Semiring.add_zero] using congrArg Triple.z recon

private theorem reverse_det {K : Type v} [Field K] (p q r : Triple K)
    (h : determinant p q r = 0) : determinant r q p = 0 := by
  dsimp [determinant, evaluate, cross] at h ⊢
  grind

private def lo (i : Fin 3) : Fin 5 := low i.castSucc
private def mid (i : Fin 3) : Fin 5 := high i.castSucc
private def hi (i : Fin 3) : Fin 5 := high i.succ

private theorem consecutive_window (a b c : Fin 5) (h : consecutive a b c) :
    ∃ i : Fin 3, (a=lo i ∧ b=mid i ∧ c=hi i) ∨ (a=hi i ∧ b=mid i ∧ c=lo i) := by
  have finite : ∀ a b c : Fin 5, consecutive a b c →
      ∃ i : Fin 3, (a=lo i ∧ b=mid i ∧ c=hi i) ∨ (a=hi i ∧ b=mid i ∧ c=lo i) := by decide
  exact finite a b c h

/-- Straight side transport makes global covectors. For each consecutive
three-by-three window, two locally continued diagonals give both required
collinearities. No global incidence pattern is assumed. -/
theorem projective_grid_of_joins {F : Type u} {K : Type v} [Field K]
    (step : Move → F → Option F) (l : Lines F K) (g : Realization step l)
    (cell : Fin 4 → Fin 4 → F) (joins : Joins step cell) :
    ∃ L C : Fin 5 → Triple K, SquareGrid L C ∧ ∀ j, ∃ f b, L j = l.row f b := by
  let L := boundary (fun j side => l.row (cell 0 j) side)
  let C := boundary (fun i side => l.col (cell i 0) side)
  have rowSide (i j : Fin 4) (b : Bool) : l.row (cell i j) b = L (endpoint j b) :=
    (constant4 (fun k => l.row (cell k j) b)
      (fun k => (g.eastLines _ _ (joins.eastEdge k j)).1 b) i).trans
        (boundary_at (fun j side => l.row (cell 0 j) side) (fun k => (g.northLines _ _ (joins.northEdge 0 k)).2) j b).symm
  have colSide (i j : Fin 4) (b : Bool) : l.col (cell i j) b = C (endpoint i b) :=
    (constant4 (fun k => l.col (cell i k) b)
      (fun k => (g.northLines _ _ (joins.northEdge i k)).1 b) j).trans
        (boundary_at (fun i side => l.col (cell i 0) side) (fun k => (g.eastLines _ _ (joins.eastEdge k 0)).2) i b).symm
  have label (i j : Fin 4) (x y : Bool) :
      corner l (cell i j) x y = mark L C (endpoint j y) (endpoint i x) := by
    unfold corner mark
    rw [rowSide,colSide]
  have block (i j : Fin 3) :
      determinant (mark L C (lo j) (lo i)) (mark L C (mid j) (mid i))
        (mark L C (hi j) (hi i)) = 0 ∧
      determinant (mark L C (lo j) (hi i)) (mark L C (mid j) (mid i))
        (mark L C (hi j) (lo i)) = 0 := by
    let f := cell i.castSucc j.castSucc
    let e := cell i.succ j.castSucc
    let n := cell i.castSucc j.succ
    let ne := cell i.succ j.succ
    have opp := g.opposite f e n ne (joins.eastEdge i j.castSucc)
      (joins.northEdge i.castSucc j) (joins.northEdge i.succ j) (joins.eastEdge i j.succ)
    constructor
    · have collinear := common_line (l.rising f) (corner l f false false)
        (corner l f true true) (corner l ne true true) (g.risingLine f).1
        ((g.risingLine f).2 false) ((g.risingLine f).2 true)
        (by rw [opp.1]; exact (g.risingLine ne).2 true)
      simpa only [f,ne,label,endpoint,lo,mid,hi,low,high] using collinear
    · have collinear := common_line (l.falling e) (corner l e true false)
        (corner l e false true) (corner l n false true) (g.fallingLine e).1
        ((g.fallingLine e).2 true) ((g.fallingLine e).2 false)
        (by rw [opp.2]; exact (g.fallingLine n).2 false)
      have shared : ∀ k : Fin 3, k.succ.castSucc = k.castSucc.succ := by decide
      simpa only [e,n,label,endpoint,lo,mid,hi,low,high,shared] using collinear
  refine ⟨L,C,⟨?_,?_,?_⟩,fun j => ⟨cell 0 (cellAt j),farSide j,rfl⟩⟩
  · intro i k j hik
    have trace := g.northTrace (fun t => cell (cellAt j) t)
      (fun t => joins.northEdge (cellAt j) t) (farSide j)
    have sep := trace_separates trace i k hik
    simpa only [label,coverIndex] using sep
  · intro i j k hjk
    have trace := g.eastTrace (fun t => cell t (cellAt i))
      (fun t => joins.eastEdge t (cellAt i)) (farSide i)
    have sep := trace_separates trace j k hjk
    simpa only [label,coverIndex] using sep
  · intro a b c i j k habc hijk
    obtain ⟨y, ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩ := consecutive_window a b c habc
    · obtain ⟨x, ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩ := consecutive_window i j k hijk
      · exact (block x y).1
      · exact (block x y).2
    · obtain ⟨x, ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩⟩ := consecutive_window i j k hijk
      · exact reverse_det _ _ _ (block x y).2
      · exact reverse_det _ _ _ (block x y).1

/-- A point in the projective plane is incident to at most four distinct
lines of the arrangement. Distinctness uses the projective cross product. -/
def FourLineCap {K : Type v} [Field K] (belongs : Triple K → Prop) : Prop :=
  ∀ L : Fin 5 → Triple K, (∀ j, belongs (L j)) →
    (∀ i j, i ≠ j → cross (L i) (L j) ≠ origin) →
    ∀ p : Triple K, p ≠ origin → ¬ ∀ j, evaluate (L j) p = 0

private theorem separated_rows {K : Type v} [Field K] {L C : Fin 5 → Triple K}
    (grid : SquareGrid L C) (i k : Fin 5) (hik : i ≠ k) :
    cross (L i) (L k) ≠ origin := by
  have distinct := grid.separateOnColumn i k 0 hik
  have off := mark_off_other_row (L i) (L k) (C 0) distinct
  intro he
  apply off
  have cyclic : evaluate (L i) (cross (L k) (C 0)) =
      evaluate (C 0) (cross (L i) (L k)) := by dsimp [evaluate,cross]; grind
  rw [cyclic,he]
  dsimp [evaluate,origin]
  grind

/-- A successful comb would produce five different arrangement lines
incident to the same nonzero point. The local diamond comes from the
eight-sector calculation and primitive-edge gluing. -/
theorem no_complete_comb {F : Type u} {V : Type w} {K : Type v} [Field K]
    (step : Move → F → Option F) (star : F → Bool → Bool → SquareStar.Corner V)
    (edgeGluing : SquareStar.PrimitiveEdgeGluing step star)
    (l : Lines F K) (g : Realization step l) (belongs : Triple K → Prop)
    (rowBelongs : ∀ f side, belongs (l.row f side)) (cap : FourLineCap belongs)
    (root : F) : ¬ all_cells_reached step root := by
  intro reached
  obtain ⟨cell,joins,_⟩ := glue_comb step root (SquareStar.local_diamond step star edgeGluing) reached
  obtain ⟨L,C,grid,represented⟩ := projective_grid_of_joins step l g cell joins
  have included (j : Fin 5) : belongs (L j) := by
    obtain ⟨f,b,h⟩ := represented j
    rw [h]
    exact rowBelongs f b
  obtain ⟨p,hp,on⟩ := rows_concur L C grid
  exact cap L included (separated_rows grid) p hp on

/-- Geometric version of the frame bound, with no input asserting that a
completed comb is impossible. The boundary identifies the physical side of
each exposed good square independently of its eight choices of frame. -/
theorem geometric_square_packing {V : Type u} {K : Type v} [Field K] (G U : Nat)
    (step back : Move → Fin (8*G) → Option (Fin (8*G)))
    (inverse : ∀ d f g, step d f = some g → back d g = some f)
    (boundarySide : Fin U → Fin G × Fin 4)
    (exposed : ∀ d f, step d f = none →
      ∃ u, boundarySide u = (squareOf f, physicalSide d (orientationOf f)))
    (star : Fin (8*G) → Bool → Bool → SquareStar.Corner V)
    (edgeGluing : SquareStar.PrimitiveEdgeGluing step star)
    (l : Lines (Fin (8*G)) K) (g : Realization step l) (belongs : Triple K → Prop)
    (rowBelongs : ∀ f side, belongs (l.row f side)) (cap : FourLineCap belongs) :
    8*G ≤ 30*U :=
  exposed_square_frame_bound G U step back inverse boundarySide exposed
    (no_complete_comb step star edgeGluing l g belongs rowBelongs cap)

#print axioms glue_comb
#print axioms projective_grid_of_joins
#print axioms no_complete_comb
#print axioms geometric_square_packing

end FourPointLines.SquarePatch

