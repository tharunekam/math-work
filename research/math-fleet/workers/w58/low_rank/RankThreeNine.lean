import RankThreeSyndrome

/-! The square-free rank-three nine-cube lower construction, using the
eight-cube syndrome on both facets and the transverse parity as its last row. -/

open Finset SimpleGraph
open scoped BigOperators
open OMA.R_Erdos86_erdos_86_R2

namespace MathFleet.W58.RankThreeNine

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Axis := Fin 9
abbrev Cube := Axis → Bool
abbrev flip (x : Cube) (i : Axis) : Cube := Function.update x i (!x i)

def addBits (x y : Cube) : Cube := fun i => x i != y i

structure Probe where
  apply : Cube → Bool
  additive : ∀ x y, apply (addBits x y) = (apply x != apply y)

def firstEight (x : Cube) : RankThreeSyndrome.Cube := fun i => x i.castSucc

def liftProbe (p : RankThreeSyndrome.Probe) : Probe where
  apply x := p.apply (firstEight x)
  additive x y := p.additive (firstEight x) (firstEight y)

def low (i : Axis) : Probe :=
  if h : i.val < 8 then liftProbe (RankThreeSyndrome.low ⟨i.val, h⟩)
  else liftProbe (RankThreeSyndrome.four 0 2 4 6)

def middle (i : Axis) : Probe :=
  if h : i.val < 8 then liftProbe (RankThreeSyndrome.middle ⟨i.val, h⟩)
  else liftProbe (RankThreeSyndrome.four 1 3 5 7)

def high (i : Axis) : Probe :=
  if h : i.val < 8 then liftProbe (RankThreeSyndrome.high ⟨i.val, h⟩)
  else liftProbe (RankThreeSyndrome.four 0 2 4 6)

def readout (i : Axis) (a b c : Bool) : Bool :=
  if h : i.val < 8 then RankThreeSyndrome.readout ⟨i.val, h⟩ a b c else a != b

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

theorem graph_le : graph ≤ hypercube 9 := by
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

theorem direction_counts : ∀ i : Axis, directionCount i = if i = 0 then 448 else if i = 8 then 256 else 320 := by
  decide +kernel

theorem edge_count : graph.edgeSet.ncard = 1472 := by
  classical
  have h := sum_adj_dir_eq_sum_degree graph graph_le
  change (∑ i : Axis, ∑ x : Cube, if graph.Adj x (flip x i) then (1 : Nat) else 0) =
    2 * graph.edgeSet.ncard at h
  simp_rw [adj_flip_iff] at h
  change (∑ i : Axis, directionCount i) = 2 * graph.edgeSet.ncard at h
  simp_rw [direction_counts] at h
  have k : (∑ i : Axis, if i = 0 then (448 : Nat) else if i = 8 then 256 else 320) = 2944 := by decide +kernel
  omega

#print axioms three_probes
#print axioms square_free
#print axioms direction_counts
#print axioms edge_count

end MathFleet.W58.RankThreeNine
