import Q6Witness
import CubeFaceBridge

/-! A square-free 113-edge subgraph of the canonical six-cube. The parity
orientation of every cube edge has a strict potential and hence no directed
cycle. All finite computations use the kernel decision procedure. -/

open Finset SimpleGraph
open scoped BigOperators
open OMA.R_Erdos86_erdos_86_R2

namespace MathFleet.W58.Q6AcyclicWitness

open MathFleet.W58.Q6Witness (Vertex Axis bitAt edge)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Cube := Fin 6 → Bool
private abbrev toggle (v : Cube) (i : Axis) : Cube := Function.update v i (!v i)

def mask : Nat := 0x6b9e96699ca7d77f69b696695997a4fb69b69669dee96c9b

def decode (x : Vertex) (i : Axis) : Bool := bitAt x.val i.val

private def pack (a b c d e f : Bool) : Vertex :=
  ⟨(a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat) % 64,
    Nat.mod_lt _ (by decide)⟩

def encode (v : Cube) : Vertex := pack (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)

private def selectBit (a b c d e f : Bool) (i : Axis) : Bool :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

private theorem decode_pack : ∀ (a b c d e f : Bool) (i : Axis),
    decode (pack a b c d e f) i = selectBit a b c d e f i := by
  decide +kernel

theorem decode_encode (v : Cube) : decode (encode v) = v := by
  funext i
  change decode (pack (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) i = v i
  rw [decode_pack]
  fin_cases i <;> rfl

private theorem encode_decode : ∀ x : Vertex, encode (decode x) = x := by
  decide +kernel

def codes : Cube ≃ Vertex where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

private theorem decode_flip_bit : ∀ (x : Vertex) (i j : Axis),
    decode (Q6Witness.flip x i) j = toggle (decode x) i j := by
  decide +kernel

theorem encode_toggle (v : Cube) (i : Axis) :
    encode (toggle v i) = Q6Witness.flip (encode v) i := by
  apply codes.symm.injective
  change decode (encode (toggle v i)) = decode (Q6Witness.flip (encode v) i)
  have hf : decode (Q6Witness.flip (encode v) i) = toggle (decode (encode v)) i :=
    funext (decode_flip_bit (encode v) i)
  simp only [hf, decode_encode]

def row (v : Cube) (i : Axis) : Bool := edge mask (encode v) i

private theorem row_toggle (v : Cube) (i : Axis) : row (toggle v i) i = row v i := by
  unfold row
  rw [encode_toggle, Q6Witness.edge_unoriented]

def graph : SimpleGraph Cube where
  Adj x y := ∃ i, y = toggle x i ∧ row x i = true
  symm := ⟨by
    rintro x y ⟨i, rfl, h⟩
    exact ⟨i, (flip_invol x i).symm, (row_toggle x i).trans h⟩⟩
  loopless := ⟨by
    rintro v ⟨i, h, _⟩
    exact flip_ne_self v i h.symm⟩

theorem graph_le : graph ≤ hypercube 6 := by
  rintro x y ⟨i, h, _⟩
  exact hypercube_adj_iff_exists_flip.mpr ⟨i, h⟩

theorem graph_adj (v : Cube) (i : Axis) : graph.Adj v (toggle v i) ↔ row v i = true := by
  constructor
  · rintro ⟨j, h, hr⟩
    by_cases hij : i = j
    · simpa only [hij] using hr
    · exact (flip_ne_flip v hij h).elim
  · intro hr
    exact ⟨i, rfl, hr⟩

private theorem no_four : ∀ (x : Vertex) (i j : Axis), i ≠ j →
    ¬ (edge mask x i = true ∧ edge mask (Q6Witness.flip x i) j = true ∧
       edge mask (Q6Witness.flip x j) i = true ∧ edge mask x j = true) := by
  decide +kernel

theorem graph_free : ¬ cycleGraph 4 ⊑ graph := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square graph graph_le
  rintro v i j hij ⟨a, b, c, d⟩
  have hc : graph.Adj (toggle v j) (toggle (toggle v j) i) := by
    rw [← show toggle (toggle v i) j = toggle (toggle v j) i from flip_comm v hij]
    exact c.symm
  have hb := (graph_adj (toggle v i) j).mp b
  have hi := (graph_adj (toggle v j) i).mp hc
  unfold row at hb hi
  rw [encode_toggle] at hb hi
  exact no_four (encode v) i j hij
    ⟨(graph_adj v i).mp a, hb, hi, (graph_adj v j).mp d.symm⟩

def codedDegree (x : Vertex) : ℕ :=
  ((Finset.univ : Finset Axis).filter (fun i => edge mask x i = true)).card

private theorem total_degree : (∑ x : Vertex, codedDegree x) = 226 := by
  decide +kernel

open scoped Classical in
theorem graph_degree (v : Cube) : graph.degree v = codedDegree (encode v) := by
  rw [degree_eq_card_flip graph graph_le v]
  unfold codedDegree
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact graph_adj v i

open scoped Classical in
theorem graph_edges : graph.edgeSet.ncard = 113 := by
  have h : 2 * graph.edgeSet.ncard = 226 := calc
    2 * graph.edgeSet.ncard = ∑ v : Cube, graph.degree v :=
      (sum_degree_eq_twice_ncard graph).symm
    _ = ∑ v : Cube, codedDegree (encode v) :=
      Finset.sum_congr rfl (fun v _ => graph_degree v)
    _ = ∑ x : Vertex, codedDegree x := Equiv.sum_comp codes codedDegree
    _ = 226 := total_degree
  omega

def rankTable : List Nat := [
  0,7,23,15,3,4,24,25,51,8,52,31,19,9,60,30,
  1,6,22,18,2,5,29,28,46,42,53,43,21,20,55,45,
  37,10,38,16,36,35,40,39,58,33,59,32,61,34,62,63,
  12,11,48,17,14,13,49,50,47,41,54,44,26,27,57,56]

def codeRank (x : Vertex) : ℕ := rankTable.getD x.val 0
def height (v : Cube) : ℕ := codeRank (encode v)
def EvenVertex (v : Cube) : Prop := (∑ i : Axis, (v i).toNat) % 2 = 0

private theorem rank_certificate : ∀ (x : Vertex) (i : Axis),
    ((edge mask x i = true ↔ EvenVertex (decode x)) ↔
       codeRank x < codeRank (Q6Witness.flip x i)) := by
  unfold EvenVertex
  decide +kernel

/-- A retained edge points from its even end, and a missing edge points
from its odd end. -/
def Arc (x y : Cube) : Prop :=
  (hypercube 6).Adj x y ∧ (graph.Adj x y ↔ EvenVertex x)

theorem arc_iff_height (x y : Cube) :
    Arc x y ↔ (hypercube 6).Adj x y ∧ height x < height y := by
  unfold Arc
  by_cases h : (hypercube 6).Adj x y
  · obtain ⟨i, rfl⟩ := hypercube_adj_iff_exists_flip.mp h
    rw [graph_adj]
    have hr := rank_certificate (encode x) i
    rw [decode_encode] at hr
    unfold height
    rw [encode_toggle]
    exact ⟨fun hxy => ⟨hxy.1, hr.mp hxy.2⟩, fun hxy => ⟨hxy.1, hr.mpr hxy.2⟩⟩
  · exact ⟨fun hxy => (h hxy.1).elim, fun hxy => (h hxy.1).elim⟩

theorem reachable_lt {x y : Cube} (h : Relation.TransGen Arc x y) :
    height x < height y := by
  induction h with
  | single h => exact ((arc_iff_height _ _).mp h).2
  | tail _ h ih => exact lt_trans ih ((arc_iff_height _ _).mp h).2

theorem acyclic (v : Cube) : ¬ Relation.TransGen Arc v v :=
  fun h => (lt_irrefl (height v)) (reachable_lt h)

theorem exact_witness : graph ≤ hypercube 6 ∧ (¬ cycleGraph 4 ⊑ graph) ∧
    graph.edgeSet.ncard = 113 ∧ ∀ v, ¬ Relation.TransGen Arc v v :=
  ⟨graph_le, graph_free, graph_edges, acyclic⟩

theorem face_histogram : Q6Witness.histogram mask = [1, 16, 120, 103, 0] := by
  decide +kernel

end MathFleet.W58.Q6AcyclicWitness

#print axioms MathFleet.W58.Q6AcyclicWitness.exact_witness
#print axioms MathFleet.W58.Q6AcyclicWitness.face_histogram
