import OMAReductions.R_Erdos86_erdos_86_R2

/-!
Research helpers for the exact Erdős 86 target.

The square-to-cycle construction is reused from the canonical reduction by
@sanchan. These helpers upgrade that local construction to a disjointness and
exact counting interface for second neighborhoods. They do not prove the
asymptotic conjecture or assume either remaining reduction hypothesis.
-/

open SimpleGraph Finset
open scoped Classical BigOperators

namespace Erdos86W33

lemma commonNeighbors_subsingleton {V : Type*} (G : SimpleGraph V)
    (hfree : ¬ cycleGraph 4 ⊑ G) {x y : V} (hxy : x ≠ y) :
    (G.commonNeighbors x y).Subsingleton := by
  intro a ha b hb
  by_contra hab
  exact hfree (OMA.R_Erdos86_erdos_86_R2.four_cycle G
    ha.1 ha.2.symm hb.2 hb.1.symm hxy hab)

lemma punctured_neighborFinsets_disjoint {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hfree : ¬ cycleGraph 4 ⊑ G)
    {v x y : V} (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) :
    Disjoint ((G.neighborFinset x).erase v) ((G.neighborFinset y).erase v) := by
  apply Finset.disjoint_left.mpr
  intro z hzx hzy
  have hzv : z ≠ v := (Finset.mem_erase.mp hzx).1
  have hxz : G.Adj x z :=
    (SimpleGraph.mem_neighborFinset G x z).mp (Finset.mem_erase.mp hzx).2
  have hyz : G.Adj y z :=
    (SimpleGraph.mem_neighborFinset G y z).mp (Finset.mem_erase.mp hzy).2
  exact hfree (OMA.R_Erdos86_erdos_86_R2.four_cycle G
    hvx hxz hyz.symm hvy.symm hzv.symm hxy)

lemma card_punctured_secondNeighborhood {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hfree : ¬ cycleGraph 4 ⊑ G) (v : V) :
    ((G.neighborFinset v).biUnion fun w => (G.neighborFinset w).erase v).card =
      ∑ w ∈ G.neighborFinset v, (G.degree w - 1) := by
  calc
    ((G.neighborFinset v).biUnion fun w => (G.neighborFinset w).erase v).card =
        ∑ w ∈ G.neighborFinset v, ((G.neighborFinset w).erase v).card := by
      apply Finset.card_biUnion
      intro x hx y hy hxy
      exact punctured_neighborFinsets_disjoint G hfree
        ((SimpleGraph.mem_neighborFinset G v x).mp hx)
        ((SimpleGraph.mem_neighborFinset G v y).mp hy) hxy
    _ = ∑ w ∈ G.neighborFinset v, (G.degree w - 1) := by
      apply Finset.sum_congr rfl
      intro w hw
      have hvw : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
      have hv : v ∈ G.neighborFinset w :=
        (SimpleGraph.mem_neighborFinset G w v).mpr hvw.symm
      rw [Finset.card_erase_of_mem hv, SimpleGraph.card_neighborFinset_eq_degree]

lemma neighbor_excess_le_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hfree : ¬ cycleGraph 4 ⊑ G) (v : V) (S : Finset V)
    (hS : ∀ w ∈ G.neighborFinset v, (G.neighborFinset w).erase v ⊆ S) :
    (∑ w ∈ G.neighborFinset v, (G.degree w - 1)) ≤ S.card := by
  rw [← card_punctured_secondNeighborhood G hfree v]
  apply Finset.card_le_card
  intro z hz
  rcases Finset.mem_biUnion.mp hz with ⟨w, hw, hzw⟩
  exact hS w hw hzw

lemma cube_punctured_neighborFinsets_disjoint {n : ℕ}
    (H : SimpleGraph (Fin n → Bool)) (hfree : ¬ cycleGraph 4 ⊑ H)
    (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j)
    (hi : H.Adj v (Function.update v i (!v i)))
    (hj : H.Adj v (Function.update v j (!v j))) :
    Disjoint ((H.neighborFinset (Function.update v i (!v i))).erase v)
      ((H.neighborFinset (Function.update v j (!v j))).erase v) := by
  classical
  have h := punctured_neighborFinsets_disjoint H hfree hi hj
    (OMA.R_Erdos86_erdos_86_R2.flip_ne_flip v hij)
  simpa only [Finset.disjoint_left, Finset.mem_erase,
    SimpleGraph.mem_neighborFinset] using h

end Erdos86W33
#print "FLEET_AUDIT_942590ce1d804859e668cf8757d5867a"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.four_cycle
#print "FLEET_AUDIT_e2ab8b785fa9c4ce10382e6170c062a4"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.flip_ne_flip
#print "FLEET_AUDIT_fd7695ac92101b45b1b27fc29b8fd990"
#print axioms _root_.Erdos86W33.commonNeighbors_subsingleton
#print "FLEET_AUDIT_d0c8d5925b1ad4b0d36b5d1191e75bc9"
#print axioms _root_.Erdos86W33.punctured_neighborFinsets_disjoint
#print "FLEET_AUDIT_57b92045bbf8ccdf70451ff9ae0d7513"
#print axioms _root_.Erdos86W33.card_punctured_secondNeighborhood
#print "FLEET_AUDIT_cb1002e583cfb975b165decade098d83"
#print axioms _root_.Erdos86W33.neighbor_excess_le_card
#print "FLEET_AUDIT_24adaf726c1e56d36f31a19f4aeb7dc5"
#print axioms _root_.Erdos86W33.cube_punctured_neighborFinsets_disjoint
