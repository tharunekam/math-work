import RamseyCographLeaves
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace RamseyCographLeaves

variable {V : Type*} [DecidableEq V]

def Witness (G : SimpleGraph V) (A : Finset V) (n : ℕ) : Prop :=
  ∃ s ⊆ A, G.IsNClique n s

def Cross (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, G.Adj u v

/-- Actual disjoint vertex sets realize a join pattern. Each leaf contains
an internal monochromatic clique of either prescribed color. -/
def Realizes (G : SimpleGraph V) (q : ℕ) : Pattern → Finset V → Prop
  | .leaf, W => Witness G W q ∧ Witness Gᶜ W q
  | .node red left right, W =>
    ∃ A B : Finset V, A ⊆ W ∧ B ⊆ W ∧ Disjoint A B ∧
      (if red then Cross G A B else Cross Gᶜ A B) ∧
      Realizes G q left A ∧ Realizes G q right B

omit [DecidableEq V] in
private theorem enlarge {G : SimpleGraph V} {A W : Finset V} {n : ℕ}
    (h : Witness G A n) (sub : A ⊆ W) : Witness G W n := by
  obtain ⟨s,hs,clique⟩ := h
  exact ⟨s,hs.trans sub,clique⟩

omit [DecidableEq V] in
private theorem choose_max {G : SimpleGraph V} {A B W : Finset V} {q a b : ℕ}
    (wa : Witness G A (q*a)) (wb : Witness G B (q*b)) (aW : A ⊆ W) (bW : B ⊆ W) :
    Witness G W (q * max a b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact enlarge wb bW
  · rw [max_eq_left h]
    exact enlarge wa aW

/-- A homogeneous bipartite join adds the two clique cardinalities. -/
theorem join_witness {G : SimpleGraph V} {A B W : Finset V} {a b : ℕ}
    (wa : Witness G A a) (wb : Witness G B b) (aW : A ⊆ W) (bW : B ⊆ W)
    (dis : Disjoint A B) (cross : Cross G A B) : Witness G W (a+b) := by
  obtain ⟨s,hs,cs⟩ := wa
  obtain ⟨t,ht,ct⟩ := wb
  have dst : Disjoint s t :=
    Finset.disjoint_left.mpr (fun _ h₁ h₂ => Finset.disjoint_left.mp dis (hs h₁) (ht h₂))
  refine ⟨s ∪ t, Finset.union_subset (hs.trans aW) (ht.trans bW), ?_, ?_⟩
  · intro u hu v hv ne
    rcases Finset.mem_union.mp hu with us | ut <;> rcases Finset.mem_union.mp hv with vs | vt
    · exact cs.isClique us vs ne
    · exact cross u (hs us) v (ht vt)
    · exact G.adj_symm (cross v (hs vs) u (ht ut))
    · exact ct.isClique ut vt ne
  · rw [Finset.card_union_of_disjoint dst,cs.card_eq,ct.card_eq]

/-- The capacities of the abstract cograph give actual cliques in the root
graph and its complement. No coloring of an auxiliary complete graph is assumed. -/
theorem realized_witnesses (G : SimpleGraph V) (q : ℕ) (T : Pattern) (W : Finset V)
    (real : Realizes G q T W) :
    Witness G W (q*redOrder T) ∧ Witness Gᶜ W (q*blueOrder T) := by
  induction T generalizing W with
  | leaf => simpa only [redOrder, blueOrder, Nat.mul_one, Realizes] using real
  | node color l r il ir =>
    obtain ⟨A,B,aW,bW,dis,cross,rl,rr⟩ := real
    obtain ⟨redl,bluel⟩ := il A rl
    obtain ⟨redr,bluer⟩ := ir B rr
    cases color
    · change Witness G W (q * max (redOrder l) (redOrder r)) ∧
        Witness Gᶜ W (q * (blueOrder l + blueOrder r))
      rw [Nat.mul_add]
      exact ⟨choose_max redl redr aW bW, join_witness bluel bluer aW bW dis cross⟩
    · change Witness G W (q * (redOrder l + redOrder r)) ∧
        Witness Gᶜ W (q * max (blueOrder l) (blueOrder r))
      rw [Nat.mul_add]
      exact ⟨join_witness redl redr aW bW dis cross, choose_max bluel bluer aW bW⟩

omit [DecidableEq V] in
private theorem lower {G : SimpleGraph V} {W : Finset V} {a b : ℕ}
    (h : a ≤ b) (w : Witness G W b) : Witness G W a := by
  obtain ⟨s,sw,cs⟩ := w
  obtain ⟨t,ts,sz⟩ := Finset.exists_subset_card_eq (h.trans cs.card_eq.ge)
  exact ⟨t,ts.trans sw,cs.isClique.subset ts,sz⟩

/-- Any actual tree with enough leaves produces the required monochromatic
clique. The degree estimates and field-specific theorem only supply splits. -/
theorem realized_forces_clique (G : SimpleGraph V) (q k : ℕ) (T : Pattern) (W : Finset V)
    (real : Realizes G q T W) (many : 4096 ≤ leaves T) (width : k ≤ q*64) :
    Witness G W k ∨ Witness Gᶜ W k := by
  obtain ⟨red,blue⟩ := realized_witnesses G q T W real
  rcases twelve_rounds T many with h | h
  · exact Or.inl (lower (width.trans (Nat.mul_le_mul_left q h)) red)
  · exact Or.inr (lower (width.trans (Nat.mul_le_mul_left q h)) blue)

omit [DecidableEq V] in
/-- Iterating an order-only rectangular extraction rule produces an actual
pattern with the prescribed number of leaves. -/
theorem tree_of_splits (G : SimpleGraph V) (q : ℕ) (M : ℕ → ℕ)
    (base : ∀ U : Finset V, M 0 ≤ U.card → Witness G U q ∧ Witness Gᶜ U q)
    (step : ∀ (j : ℕ) (U : Finset V), M (j+1) ≤ U.card →
      ∃ A B : Finset V, A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧
        (Cross G A B ∨ Cross Gᶜ A B) ∧ M j ≤ A.card ∧ M j ≤ B.card)
    (h : ℕ) (U : Finset V) (large : M h ≤ U.card) :
    ∃ T, leaves T = 2^h ∧ Realizes G q T U := by
  induction h generalizing U with
  | zero =>
    exact ⟨.leaf,rfl,base U large⟩
  | succ j ih =>
    obtain ⟨A,B,au,bu,dis,cross,a,b⟩ := step j U large
    obtain ⟨l,cl,rl⟩ := ih A a
    obtain ⟨r,cr,rr⟩ := ih B b
    have size (color : Bool) : leaves (.node color l r) = 2^(j+1) := by
      change leaves l + leaves r = 2^(j+1)
      rw [cl,cr,Nat.pow_succ,Nat.mul_two]
    rcases cross with red | blue
    · exact ⟨.node true l r,size true,A,B,au,bu,dis,red,rl,rr⟩
    · exact ⟨.node false l r,size false,A,B,au,bu,dis,blue,rl,rr⟩

/-- A finite criterion in the original graph for producing a k-clique in
one of the two colors from hereditary rectangular splitting. -/
theorem forces_from_splits (G : SimpleGraph V) (q : ℕ) (M : ℕ → ℕ)
    (base : ∀ U : Finset V, M 0 ≤ U.card → Witness G U q ∧ Witness Gᶜ U q)
    (step : ∀ (j : ℕ) (U : Finset V), M (j+1) ≤ U.card →
      ∃ A B : Finset V, A ⊆ U ∧ B ⊆ U ∧ Disjoint A B ∧
        (Cross G A B ∨ Cross Gᶜ A B) ∧ M j ≤ A.card ∧ M j ≤ B.card)
    (k : ℕ) (width : k ≤ q*64) (U : Finset V) (large : M 12 ≤ U.card) :
    Witness G U k ∨ Witness Gᶜ U k := by
  obtain ⟨T,size,real⟩ := tree_of_splits G q M base step 12 U large
  apply realized_forces_clique G q k T U real _ width
  exact size.ge

end RamseyCographLeaves

#print axioms RamseyCographLeaves.join_witness
#print axioms RamseyCographLeaves.realized_witnesses
#print axioms RamseyCographLeaves.realized_forces_clique
#print axioms RamseyCographLeaves.tree_of_splits
#print axioms RamseyCographLeaves.forces_from_splits
