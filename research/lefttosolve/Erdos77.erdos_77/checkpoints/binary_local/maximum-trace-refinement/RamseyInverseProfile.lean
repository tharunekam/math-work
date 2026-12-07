import RamseyBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos77Inverse

open SimpleGraph Finset

private theorem has_threshold (n : ℕ) : ∃ k : ℕ, n < diagonalRamsey (k+1) :=
  ⟨n,(Nat.lt_succ_self n).trans_le (Erdos77Bounds.le_diagonalRamsey (n+1))⟩

/-- The least clique cap with an actual avoiding colouring on n vertices. -/
noncomputable def guaranteedOrder (n : ℕ) : ℕ :=
  Nat.find (has_threshold n)

theorem order_upper (n : ℕ) : n < diagonalRamsey (guaranteedOrder n+1) :=
  Nat.find_spec (has_threshold n)

theorem order_mono : Monotone guaranteedOrder := by
  intro n m nm
  exact Nat.find_min' (has_threshold n) (nm.trans_lt (order_upper m))

theorem avoiding_at_order (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree (guaranteedOrder n+1) ∧
      Gᶜ.CliqueFree (guaranteedOrder n+1) :=
  Erdos77Bounds.exists_ramseyFree_of_lt (order_upper n)

theorem order_le_iff (n k : ℕ) :
    guaranteedOrder n≤k ↔ n<diagonalRamsey (k+1) := by
  constructor
  · intro le
    by_contra! below
    obtain ⟨G,red,blue⟩ := avoiding_at_order n
    have forced := Erdos77Bounds.diagonalRamsey_property_of_card (k+1)
      (show diagonalRamsey (k+1)≤Fintype.card (Fin n) by simpa using below) G
    exact forced ⟨SimpleGraph.CliqueFree.mono (Nat.succ_le_succ le) red,
      SimpleGraph.CliqueFree.mono (Nat.succ_le_succ le) blue⟩
  · exact Nat.find_min' (has_threshold n)

/-- Every vertex subset of this size has a monochromatic clique of the
claimed order; the order is attained in the opposite direction above. -/
theorem order_forced_on_set {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    (∃ C⊆s, G.IsNClique (guaranteedOrder s.card) C) ∨
    (∃ C⊆s, Gᶜ.IsNClique (guaranteedOrder s.card) C) := by
  classical
  by_cases z : guaranteedOrder s.card=0
  · exact Or.inl ⟨∅,Finset.empty_subset _,SimpleGraph.isNClique_empty.mpr z⟩
  · have prior : guaranteedOrder s.card-1<guaranteedOrder s.card := by omega
    have missing := Nat.find_min (has_threshold s.card) prior
    have threshold : diagonalRamsey (guaranteedOrder s.card)≤s.card := by
      have eq : guaranteedOrder s.card-1+1=guaranteedOrder s.card := by omega
      change ¬ s.card < diagonalRamsey (guaranteedOrder s.card-1+1) at missing
      rw [eq] at missing
      exact Nat.le_of_not_gt missing
    exact Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G _ _ s threshold

/-- The actual common weight budget used in the analytic formulation. -/
def HomogeneousWeightCap {V : Type*} (G : SimpleGraph V) (w : V → ℝ) (M : ℝ) : Prop :=
  ∀ s : Finset V, G.IsClique (s : Set V) ∨ Gᶜ.IsClique (s : Set V) →
    (∑ v∈s,w v)≤M

theorem weighted_level_bound {V : Type*} (G : SimpleGraph V)
    (w : V → ℝ) (M L : ℝ) (cap : HomogeneousWeightCap G w M)
    (s : Finset V) (heavy : ∀ v∈s,L≤w v) :
    (guaranteedOrder s.card : ℝ)*L≤M := by
  classical
  have combine (C : Finset V) (sub : C⊆s)
      (hom : G.IsClique (C : Set V) ∨ Gᶜ.IsClique (C : Set V))
      (card : C.card=guaranteedOrder s.card) : (guaranteedOrder s.card : ℝ)*L≤M := by
    have low := C.card_nsmul_le_sum w L (fun v hv => heavy v (sub hv))
    have numbered : (guaranteedOrder s.card : ℝ)*L ≤ ∑ v∈C,w v := by
      simpa only [nsmul_eq_mul,card] using low
    exact numbered.trans (cap C hom)
  rcases order_forced_on_set G s with ⟨C,sub,h⟩|⟨C,sub,h⟩
  · exact combine C sub (Or.inl h.isClique) h.card_eq
  · exact combine C sub (Or.inr h.isClique) h.card_eq

theorem two_weights_le {V : Type*} (G : SimpleGraph V) (w : V → ℝ) (M : ℝ)
    (cap : HomogeneousWeightCap G w M) {i j : V} (ne : i≠j) : w i+w j≤M := by
  classical
  have pair (H : SimpleGraph V) (adj : H.Adj i j) :
      H.IsClique (({i,j} : Finset V) : Set V) := by
    simpa only [Finset.coe_insert,Finset.coe_singleton] using
      (SimpleGraph.isClique_pair.mpr (fun _ => adj))
  by_cases edge : G.Adj i j
  · simpa [ne] using cap {i,j} (Or.inl (pair G edge))
  · simpa [ne] using cap {i,j} (Or.inr (pair Gᶜ ⟨ne,edge⟩))

theorem two_le_order (n : ℕ) (size : 2≤n) : 2≤guaranteedOrder n := by
  classical
  by_contra! small
  obtain ⟨G,red,blue⟩ := avoiding_at_order n
  have hred : G.CliqueFree 2 := SimpleGraph.CliqueFree.mono (by omega) red
  have hblue : Gᶜ.CliqueFree 2 := SimpleGraph.CliqueFree.mono (by omega) blue
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have distinct : i≠j := by
    intro eq
    have bad := congrArg Fin.val eq
    change (0:ℕ)=1 at bad
    omega
  have noRed : ¬G.Adj i j := by
    rw [SimpleGraph.cliqueFree_two.mp hred]
    simp
  have hasBlue : Gᶜ.Adj i j := ⟨distinct,noRed⟩
  rw [SimpleGraph.cliqueFree_two.mp hblue] at hasBlue
  exact hasBlue

end Erdos77Inverse

#print axioms Erdos77Inverse.order_upper
#print axioms Erdos77Inverse.order_mono
#print axioms Erdos77Inverse.avoiding_at_order
#print axioms Erdos77Inverse.order_le_iff
#print axioms Erdos77Inverse.order_forced_on_set
#print axioms Erdos77Inverse.weighted_level_bound
#print axioms Erdos77Inverse.two_weights_le
#print axioms Erdos77Inverse.two_le_order
