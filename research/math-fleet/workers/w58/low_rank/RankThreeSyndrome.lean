import CubeFaceBridge

/-! A 672-edge square-free graph on the actual eight-cube. Each direction
is a Boolean readout of three binary linear probes. -/

open Finset SimpleGraph
open scoped BigOperators
open OMA.R_Erdos86_erdos_86_R2

namespace MathFleet.W58.RankThreeSyndrome

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Axis := Fin 8
abbrev Cube := Axis → Bool
abbrev flip (x : Cube) (i : Axis) : Cube := Function.update x i (!x i)

def addBits (x y : Cube) : Cube := fun i => x i != y i

structure Probe where
  apply : Cube → Bool
  additive : ∀ x y, apply (addBits x y) = (apply x != apply y)

def parity4 (a b c d : Bool) : Bool := (a != b) != (c != d)

private theorem parity4_add : ∀ a b c d e f g h : Bool,
    parity4 (a != e) (b != f) (c != g) (d != h) =
    (parity4 a b c d != parity4 e f g h) := by
  decide +kernel

def four (a b c d : Axis) : Probe where
  apply x := parity4 (x a) (x b) (x c) (x d)
  additive x y := parity4_add (x a) (x b) (x c) (x d) (y a) (y b) (y c) (y d)

def low (i : Axis) : Probe :=
  if i.val % 2 = 0 then four 1 3 5 7 else four 0 2 4 6

def middle (i : Axis) : Probe :=
  if i.val / 2 % 2 = 0 then four 2 3 6 7 else four 0 1 4 5

def high (i : Axis) : Probe :=
  if i.val < 4 then four 4 5 6 7 else four 0 1 2 3

def row : Nat → Nat
  | 0 => 0xcd
  | 1 => 0xa7
  | 2 => 0xf4
  | 3 => 0x9e
  | 4 => 0xd3
  | 5 => 0xb9
  | 6 => 0xea
  | _ => 0x7f

def readout (i : Axis) (a b c : Bool) : Bool :=
  let u := (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)
  (((row u >>> (u ^^^ i.val)) &&& 1) == 1)

def flag (x : Cube) (i : Axis) : Bool :=
  readout i ((low i).apply x) ((middle i).apply x) ((high i).apply x)

theorem flag_invariant : ∀ (x : Cube) (i : Axis), flag (flip x i) i = flag x i := by
  decide +kernel

theorem square_flags : ∀ (x : Cube) (i j : Axis), i ≠ j →
    ¬ (flag x i = true ∧ flag (flip x i) j = true ∧
       flag (flip x j) i = true ∧ flag x j = true) := by
  decide +kernel

def graph : SimpleGraph Cube where
  Adj x y := ∃ i, y = flip x i ∧ flag x i = true
  symm := ⟨by
    rintro x y ⟨i, rfl, hi⟩
    exact ⟨i, (flip_invol x i).symm, (flag_invariant x i).trans hi⟩⟩
  loopless := ⟨by
    rintro x ⟨i, hi, _⟩
    exact flip_ne_self x i hi.symm⟩

theorem graph_le : graph ≤ hypercube 8 := by
  rintro x y ⟨i, hi, _⟩
  exact hypercube_adj_iff_exists_flip.mpr ⟨i, hi⟩

theorem adj_flip_iff (x : Cube) (i : Axis) :
    graph.Adj x (flip x i) ↔ flag x i = true := by
  constructor
  · rintro ⟨j, hj, h⟩
    have he : i = j := by
      by_contra hn
      exact flip_ne_flip x hn hj
    exact he.symm ▸ h
  · exact fun h => ⟨i, rfl, h⟩

theorem three_probes (i : Axis) :
    ∃ (p q r : Probe) (f : Bool → Bool → Bool → Bool),
      ∀ x : Cube, graph.Adj x (flip x i) ↔ f (p.apply x) (q.apply x) (r.apply x) = true :=
  ⟨low i, middle i, high i, readout i, fun x => adj_flip_iff x i⟩

theorem square_free : ¬ cycleGraph 4 ⊑ graph := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square graph graph_le
  intro x i j hij hs
  obtain ⟨a,b,c,d⟩ := hs
  have hc : graph.Adj (flip x j) (flip (flip x j) i) := by
    have h : graph.Adj (flip x j) (flip (flip x i) j) := c.symm
    rw [show flip (flip x i) j = flip (flip x j) i from flip_comm x hij] at h
    exact h
  exact square_flags x i j hij ⟨(adj_flip_iff x i).mp a,
    (adj_flip_iff (flip x i) j).mp b, (adj_flip_iff (flip x j) i).mp hc,
    (adj_flip_iff x j).mp d.symm⟩

def directionCount (i : Axis) : Nat := ∑ x : Cube, if flag x i then 1 else 0

theorem direction_counts : ∀ i : Axis, directionCount i = if i = 0 then 224 else 160 := by
  decide +kernel

theorem edge_count : graph.edgeSet.ncard = 672 := by
  classical
  have h := sum_adj_dir_eq_sum_degree graph graph_le
  change (∑ i : Axis, ∑ x : Cube, if graph.Adj x (flip x i) then (1 : Nat) else 0) =
    2 * graph.edgeSet.ncard at h
  simp_rw [adj_flip_iff] at h
  change (∑ i : Axis, directionCount i) = 2 * graph.edgeSet.ncard at h
  simp_rw [direction_counts] at h
  have k : (∑ i : Axis, if i = 0 then (224 : Nat) else 160) = 1344 := by decide +kernel
  omega

#print axioms three_probes
#print axioms square_free
#print axioms direction_counts
#print axioms edge_count

end MathFleet.W58.RankThreeSyndrome
