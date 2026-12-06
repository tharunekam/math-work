import Mathlib

namespace Erdos165.PortRankFour

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def adj (x y : Fin 13) : Prop :=
  (x.val + 13 - y.val) % 13 = 1 ∨
  (x.val + 13 - y.val) % 13 = 5 ∨
  (x.val + 13 - y.val) % 13 = 8 ∨
  (x.val + 13 - y.val) % 13 = 12

instance (x y : Fin 13) : Decidable (adj x y) := by
  unfold adj
  infer_instance

def port (i : Fin 6) : Finset (Fin 13) :=
  match i.val with
  | 0 => {0,3,6,10}
  | 1 => {1,4,7,10}
  | 2 => {2,4,8,11}
  | 3 => {5,7,9,11}
  | 4 => {1,3,5,12}
  | _ => {2,6,9,12}

def Indep (S : Finset (Fin 13)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ adj x y

instance (S : Finset (Fin 13)) : Decidable (Indep S) := by
  unfold Indep
  infer_instance

def hit (S : Finset (Fin 13)) : Finset (Fin 6) :=
  Finset.univ.filter (fun i => (S ∩ port i).Nonempty)

/-- All checks are finite closed propositions, with kernel decide only. -/
theorem private_symm : ∀ x y : Fin 13, adj x y → adj y x := by decide

theorem private_loopless : ∀ x : Fin 13, ¬ adj x x := by decide

theorem private_triangleFree : ∀ x y z : Fin 13,
    ¬ (adj x y ∧ adj y z ∧ adj z x) := by decide

theorem port_independent : ∀ i : Fin 6, Indep (port i) := by decide

theorem private_rank : ∀ S : Finset (Fin 13), Indep S → S.card ≤ 4 := by decide

theorem private_rank_attained :
    ∃ S : Finset (Fin 13), Indep S ∧ S.card = 4 := by
  refine ⟨{0,2,4,6}, ?_⟩
  decide

theorem hall_cover : ∀ S : Finset (Fin 13), Indep S →
    S.card ≤ (hit S).card := by decide

/-- The independent port part and the private part together have rank
at most six. All six ports themselves form a witness attaining it. -/
theorem joint_rank (S : Finset (Fin 13)) (T : Finset (Fin 6))
    (hS : Indep S) (hT : ∀ i ∈ T, ∀ x ∈ S, x ∉ port i) :
    S.card + T.card ≤ 6 := by
  classical
  have hd : Disjoint T (hit S) := by
    rw [Finset.disjoint_left]
    intro i hiT hiHit
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hiHit).2
    exact hT i hiT x (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  have hc := Finset.card_union_of_disjoint hd
  have hu := Finset.card_le_card (Finset.subset_univ (T ∪ hit S))
  simp at hu
  have hS' := hall_cover S hS
  omega

end Erdos165.PortRankFour

#print axioms Erdos165.PortRankFour.private_symm
#print axioms Erdos165.PortRankFour.private_loopless
#print axioms Erdos165.PortRankFour.private_triangleFree
#print axioms Erdos165.PortRankFour.port_independent
#print axioms Erdos165.PortRankFour.private_rank
#print axioms Erdos165.PortRankFour.private_rank_attained
#print axioms Erdos165.PortRankFour.hall_cover
#print axioms Erdos165.PortRankFour.joint_rank
