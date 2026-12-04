import OMAReductions.R_Erdos86_erdos_86_R2

/-!
# Coordinate faces characterize four-cycles in cube subgraphs

This research helper supplies the converse to the canonical reduction's
`no_square_of_c4_free`. It uses only the already proved flip interface, and
does not use the remaining Erdős 86 reduction hypotheses.
-/

open SimpleGraph

namespace MathFleet.W33.CubeBridge

abbrev flip {n : ℕ} (v : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update v i (!v i)

lemma cube_common_neighbor {n : ℕ} (v w : Fin n → Bool) {i j : Fin n}
    (hij : i ≠ j) (hw : w ≠ v)
    (hi : (hypercube n).Adj (flip v i) w)
    (hj : (hypercube n).Adj (flip v j) w) :
    w = flip (flip v i) j := by
  obtain ⟨k, hk⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp hi
  obtain ⟨l, hl⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp hj
  change w = flip (flip v i) k at hk
  change w = flip (flip v j) l at hl
  have hlj : l ≠ j := by
    intro h
    subst l
    apply hw
    simpa only [flip, OMA.R_Erdos86_erdos_86_R2.flip_invol] using hl
  have hkj : k = j := by
    by_contra hkj
    have hjk : j ≠ k := fun h => hkj h.symm
    have h := congrFun (hk.symm.trans hl) j
    simp [flip, Function.update_of_ne hij.symm,
      Function.update_of_ne hjk, Function.update_of_ne hlj.symm] at h
  simpa only [hkj] using hk

lemma c4_free_of_no_square {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n)
    (hface : ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
      ¬ (H.Adj v (flip v i) ∧
        H.Adj (flip v i) (flip (flip v i) j) ∧
        H.Adj (flip (flip v i) j) (flip v j) ∧
        H.Adj (flip v j) v)) :
    ¬ cycleGraph 4 ⊑ H := by
  rintro ⟨f⟩
  have e01 : H.Adj (f 0) (f 1) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (0 : Fin 4) 1)
  have e12 : H.Adj (f 1) (f 2) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (1 : Fin 4) 2)
  have e23 : H.Adj (f 2) (f 3) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (2 : Fin 4) 3)
  have e30 : H.Adj (f 3) (f 0) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (3 : Fin 4) 0)
  obtain ⟨i, hi⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp (hH e01)
  obtain ⟨j, hj⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp (hH e30.symm)
  change f 1 = flip (f 0) i at hi
  change f 3 = flip (f 0) j at hj
  have hij : i ≠ j := by
    intro h
    have h13 : f (1 : Fin 4) = f 3 := by simpa only [hi, hj, h]
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h13)
  have h20 : f (2 : Fin 4) ≠ f 0 := by
    intro h
    exact (by decide : (2 : Fin 4) ≠ 0) (f.injective h)
  have h2 : f 2 = flip (flip (f 0) i) j :=
    cube_common_neighbor (f 0) (f 2) hij h20
      (by simpa only [hi] using hH e12)
      (by simpa only [hj] using hH e23.symm)
  apply hface (f 0) i j hij
  exact ⟨by simpa only [hi] using e01,
    by simpa only [hi, h2] using e12,
    by simpa only [h2, hj] using e23,
    by simpa only [hj] using e30⟩

lemma c4_free_iff_no_square {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) :
    (¬ cycleGraph 4 ⊑ H) ↔
      ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
        ¬ (H.Adj v (flip v i) ∧
          H.Adj (flip v i) (flip (flip v i) j) ∧
          H.Adj (flip (flip v i) j) (flip v j) ∧
          H.Adj (flip v j) v) := by
  constructor
  · intro hfree v i j hij
    exact OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free H hfree v hij
  · exact c4_free_of_no_square H hH

end MathFleet.W33.CubeBridge


/-!
## An actual C4-free cube graph with 73 distinct antipodal paths

The finite computations below concern `SimpleGraph` adjacency and genuine
walks. This is an existence certificate, with no optimality assertion and no
claim to settle the asymptotic Erdős 86 statement.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace MathFleet.W33.GraphWitness6

open MathFleet.W33.CubeBridge

abbrev Cube := Fin 6 → Bool

def zeroVertex : Cube := fun _ => false
def oneVertex : Cube := fun _ => true

def outgoingMasks : List Nat :=
  [63, 6, 12, 52, 32, 56, 56, 40, 37, 18, 49, 36, 49, 2, 1, 16,
   13, 38, 4, 12, 34, 40, 9, 32, 38, 38, 5, 32, 33, 2, 1, 32,
   19, 20, 21, 24, 24, 10, 9, 16, 3, 6, 20, 20, 3, 16, 16, 0,
   12, 10, 12, 4, 11, 2, 8, 8, 3, 4, 1, 4, 1, 2, 1, 0]

def vertexCode (v : Cube) : Nat :=
  ((List.finRange 6).map fun i => if v i then 2 ^ i.val else 0).sum

def retained (v : Cube) (i : Fin 6) : Bool :=
  (outgoingMasks.getD (vertexCode v) 0).testBit i.val

def increasingEdge (v w : Cube) : Prop :=
  ∃ i : Fin 6, v i = false ∧ w = flip v i ∧ retained v i = true

instance (v w : Cube) : Decidable (increasingEdge v w) := by
  unfold increasingEdge
  infer_instance

def witnessGraph : SimpleGraph Cube where
  Adj v w := increasingEdge v w ∨ increasingEdge w v
  symm.symm _ _ := Or.symm
  loopless.irrefl v := by
    rintro (⟨i, _, h, _⟩ | ⟨i, _, h, _⟩)
    all_goals exact OMA.R_Erdos86_erdos_86_R2.flip_ne_self v i h.symm

instance : DecidableRel witnessGraph.Adj := by
  intro v w
  change Decidable (increasingEdge v w ∨ increasingEdge w v)
  infer_instance

theorem witnessGraph_le_hypercube : witnessGraph ≤ hypercube 6 := by
  intro v w h
  rcases h with ⟨i, _, hw, _⟩ | ⟨i, _, hv, _⟩
  · exact OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mpr ⟨i, hw⟩
  · exact (OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mpr ⟨i, hv⟩).symm

theorem witnessGraph_no_square :
    ∀ (v : Cube) (i j : Fin 6), i ≠ j →
      ¬ (witnessGraph.Adj v (flip v i) ∧
        witnessGraph.Adj (flip v i) (flip (flip v i) j) ∧
        witnessGraph.Adj (flip (flip v i) j) (flip v j) ∧
        witnessGraph.Adj (flip v j) v) := by
  decide +kernel

theorem witnessGraph_c4_free : ¬ cycleGraph 4 ⊑ witnessGraph :=
  c4_free_of_no_square witnessGraph witnessGraph_le_hypercube witnessGraph_no_square

def pathValid (v : Cube) : List (Fin 6) → Bool
  | [] => true
  | i :: order => decide (witnessGraph.Adj v (flip v i)) && pathValid (flip v i) order

def endpoint (v : Cube) : List (Fin 6) → Cube
  | [] => v
  | i :: order => endpoint (flip v i) order

def trajectory (v : Cube) : List (Fin 6) → List Cube
  | [] => [v]
  | i :: order => v :: trajectory (flip v i) order

def validOrders : List (List (Fin 6)) :=
  (List.finRange 6).permutations'.filter (pathValid zeroVertex)

def validTrajectories : List (List Cube) :=
  validOrders.map (trajectory zeroVertex)

theorem validOrders_length : validOrders.length = 73 := by decide +kernel

theorem validOrders_certificate :
    validOrders.all (fun order =>
      decide (endpoint zeroVertex order = oneVertex ∧ order.length = 6 ∧
        (trajectory zeroVertex order).Nodup)) = true := by
  decide +kernel

theorem validTrajectories_nodup : validTrajectories.Nodup := by decide +kernel

lemma pathValid_sound (v : Cube) (order : List (Fin 6))
    (h : pathValid v order = true) :
    ∃ p : witnessGraph.Walk v (endpoint v order),
      p.length = order.length ∧ p.support = trajectory v order := by
  induction order generalizing v with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons i order ih =>
    change decide (witnessGraph.Adj v (flip v i)) && pathValid (flip v i) order = true at h
    obtain ⟨he, hr⟩ := Bool.and_eq_true.mp h
    obtain ⟨p, hlen, hsupp⟩ := ih (flip v i) hr
    refine ⟨.cons (of_decide_eq_true he) p, ?_, ?_⟩
    · simpa only [SimpleGraph.Walk.length_cons, List.length_cons] using
        congrArg Nat.succ hlen
    · exact congrArg (List.cons v) hsupp

lemma validOrder_spec {order : List (Fin 6)} (h : order ∈ validOrders) :
    ∃ p : witnessGraph.Walk zeroVertex oneVertex,
      p.IsPath ∧ p.length = 6 ∧ p.support = trajectory zeroVertex order := by
  have hvalid : pathValid zeroVertex order = true := (List.mem_filter.mp h).2
  obtain ⟨p, hlen, hsupp⟩ := pathValid_sound zeroVertex order hvalid
  have hcert := List.all_eq_true.mp validOrders_certificate order h
  have hc : endpoint zeroVertex order = oneVertex ∧ order.length = 6 ∧
      (trajectory zeroVertex order).Nodup := of_decide_eq_true hcert
  have hp : p.IsPath := (SimpleGraph.Walk.isPath_def p).mpr (by rw [hsupp]; exact hc.2.2)
  refine ⟨p.copy rfl hc.1, ?_, ?_, ?_⟩
  · simpa only [SimpleGraph.Walk.isPath_copy] using hp
  · simpa only [SimpleGraph.Walk.length_copy, hc.2.1] using hlen
  · simpa only [SimpleGraph.Walk.support_copy] using hsupp

theorem has_73_distinct_simple_antipodal_paths :
    ∃ S : Finset (List Cube), S.card = 73 ∧
      ∀ s ∈ S, ∃ p : witnessGraph.Walk zeroVertex oneVertex,
        p.IsPath ∧ p.length = 6 ∧ p.support = s := by
  classical
  refine ⟨validTrajectories.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup validTrajectories_nodup]
    simpa only [validTrajectories, List.length_map] using validOrders_length
  · intro s hs
    obtain ⟨order, ho, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact validOrder_spec ho

theorem exists_c4_free_cube_graph_with_73_paths :
    ∃ H : SimpleGraph Cube, H ≤ hypercube 6 ∧ ¬ cycleGraph 4 ⊑ H ∧
      ∃ S : Finset (List Cube), S.card = 73 ∧
        ∀ s ∈ S, ∃ p : H.Walk zeroVertex oneVertex,
          p.IsPath ∧ p.length = 6 ∧ p.support = s :=
  ⟨witnessGraph, witnessGraph_le_hypercube, witnessGraph_c4_free,
    has_73_distinct_simple_antipodal_paths⟩

end MathFleet.W33.GraphWitness6
#print "FLEET_AUDIT_75e2bff2bc7d575b8e1f092b20c4a216"
#print axioms _root_.MathFleet.W33.CubeBridge.cube_common_neighbor
#print "FLEET_AUDIT_cb7b322c7971a05dbc17c7339359b0d8"
#print axioms _root_.MathFleet.W33.CubeBridge.c4_free_of_no_square
#print "FLEET_AUDIT_9724591364a40f07c5ca73b7ba6cc392"
#print axioms _root_.MathFleet.W33.CubeBridge.c4_free_iff_no_square
#print "FLEET_AUDIT_c72b5566eebb61c1695acb211a1389f0"
#print axioms _root_.MathFleet.W33.GraphWitness6.witnessGraph_le_hypercube
#print "FLEET_AUDIT_ae41db9b2125adf58c71d4589bfe33ac"
#print axioms _root_.MathFleet.W33.GraphWitness6.witnessGraph_no_square
#print "FLEET_AUDIT_d2a28bbd04bc419a54e61ef8f7f9a43a"
#print axioms _root_.MathFleet.W33.GraphWitness6.witnessGraph_c4_free
#print "FLEET_AUDIT_742fc5ab9900f07ac9146c2a6e0a2f19"
#print axioms _root_.MathFleet.W33.GraphWitness6.validOrders_length
#print "FLEET_AUDIT_a2d9a5768f42a9712d2a739384d6d5bd"
#print axioms _root_.MathFleet.W33.GraphWitness6.validOrders_certificate
#print "FLEET_AUDIT_5d7fe38c6e762ed923c38be4e61a9805"
#print axioms _root_.MathFleet.W33.GraphWitness6.validTrajectories_nodup
#print "FLEET_AUDIT_c9982519498f34c830b9d6bb89ea514e"
#print axioms _root_.MathFleet.W33.GraphWitness6.pathValid_sound
#print "FLEET_AUDIT_bfd7eff408d3e60c5c536dab82adc86a"
#print axioms _root_.MathFleet.W33.GraphWitness6.validOrder_spec
#print "FLEET_AUDIT_da5d2e3ebf9582c10caf25d71bbeccf1"
#print axioms _root_.MathFleet.W33.GraphWitness6.has_73_distinct_simple_antipodal_paths
#print "FLEET_AUDIT_d30fa663b234aa10f83dd75312888070"
#print axioms _root_.MathFleet.W33.GraphWitness6.exists_c4_free_cube_graph_with_73_paths
