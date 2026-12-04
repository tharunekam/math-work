/- SPDX-License-Identifier: Apache-2.0 -/
import W19TreeFilterSeparation
import W19ReachableAsymmetry
import W19WellOrderedHalfGraph

namespace W19SeparatedOrdinalLadder
open W19PrefixTree W19FairPruning W19StableTreeFilters W19PersistentOrdinalTree
  W19TreeFilterSeparation W19ReachableAsymmetry W19InducedHalfGraph Ordinal Set Filter
universe u
noncomputable section
variable {V : Type u}

def childTail (p : Node V) (k : ℕ) : Set V := {v | ∃ i>k,v∈range (child p i).2}

private theorem inherits {r p : Node V} (reach : Reach r p) (valid : NoEmpty r.1) : NoEmpty p.1 := by
  induction reach with
  | rootMem => exact valid
  | @next v reach active n ih =>
    rcases v with ⟨t,j⟩
    cases t with
    | empty => exact active.elim
    | leaf => exact active.elim
    | node f => exact ih n

theorem tail_mem (base : V) (p : Node V) (active : branch p) (valid : NoEmpty p.1) (k : ℕ) :
    childTail p k∈filterAt base p := by
  rcases p with ⟨t,j⟩
  cases t with
  | empty => exact active.elim
  | leaf => exact active.elim
  | node f =>
    change _∈Filter.bind (hyperfilter ℕ : Filter ℕ) _
    rw [Filter.mem_bind']
    have late : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),k<n := Nat.hyperfilter_le_atTop (eventually_gt_atTop k)
    exact late.mono (fun n hn => Filter.mem_of_superset
      (range_mem base (f n) (fun x=>j (toLex ⟨n,x⟩)) (valid n))
      (fun _ hv=>⟨n,hn,hv⟩))

def Ordered [Preorder V] {G : SimpleGraph V} (e : ladder ↪g G) : Prop :=
  StrictMono (fun i=>e (.inl i)) ∧ StrictMono (fun i=>e (.inr i)) ∧
    ((∀ i j : ℕ,e (.inl i)<e (.inr j)) ∨ (∀ i j : ℕ,e (.inr j)<e (.inl i)))

/-- The stage sets and the two prescribed lower bounds on child indices may vary
independently after the ordered presentation and its two winning nodes are fixed. -/
theorem at_nodes [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph V) (free : G.CliqueFree 3)
    (t : Tree) (j : Leaf t→V) (mono : StrictMono j) (base : V) (nt : NoEmpty t)
    {p q : Node V} (rp : Reach ⟨t,j⟩ p) (rq : Reach ⟨t,j⟩ q) (activeP : branch p) (activeQ : branch q)
    (asym : Asymmetric G base p q) (sL sR : ℕ→Set V)
    (hl : ∀ n,sL n∈filterAt base p) (hr : ∀ n,sR n∈filterAt base q) (cutL cutR : ℕ→ℕ) :
    ∃ e : ladder ↪g G,Ordered e ∧ ∀ n,
      e (.inl n)∈childTail p (cutL n) ∧ e (.inr n)∈childTail q (cutR n) ∧
      e (.inl n)∈sL n ∧ e (.inr n)∈sR n := by
  have ne : p≠q := by
    rintro rfl
    exact asym.2 asym.1
  obtain ⟨A,ha,B,hb,ordering⟩ := separates base t j mono nt rp rq ne
  let F := filterAt base p
  let D := filterAt base q
  let left (n : ℕ) := childTail p (cutL n) ∩ sL n
  let right (n : ℕ) := childTail q (cutR n) ∩ sR n
  have leftMem (n) : left n∈F := Filter.inter_mem (f:=(F : Filter V))
    (tail_mem base p activeP (inherits rp nt) _) (hl n)
  have rightMem (n) : right n∈D := Filter.inter_mem (f:=(D : Filter V))
    (tail_mem base q activeQ (inherits rq nt) _) (hr n)
  obtain ⟨e,em,rm,placed⟩ := W19WellOrderedHalfGraph.on_regions G free F D asym.1 asym.2
    A B ha hb left right leftMem rightMem
  refine ⟨e,⟨em,rm,?_⟩,fun n=>⟨(placed n).2.2.1.1,(placed n).2.2.2.1,
    (placed n).2.2.1.2,(placed n).2.2.2.2⟩⟩
  rcases ordering with first|last
  · exact Or.inl (fun i k=>first _ (placed i).1 _ (placed k).2.1)
  · exact Or.inr (fun i k=>last _ (placed i).1 _ (placed k).2.1)

/-- A triangle-free countergraph on a countable omega power contains an induced infinite
half-graph with increasing sides, one whole side preceding the other. -/
theorem ordinal (δ : Ordinal.{0}) (hc : δ.card≤Cardinal.aleph0)
    (G : SimpleGraph (ω^δ).ToType) (free : G.CliqueFree 3)
    (bad : ¬∃ I : Set (ω^δ).ToType,G.IsIndepSet I ∧ typeLT I=ω^δ) :
    ∃ e : ladder ↪g G,Ordered e := by
  obtain ⟨t,j,base,nt,_,p,q,rp,rq,bp,bq,a⟩ := W19ReachableAsymmetry.ordinal δ hc G free bad
  obtain ⟨e,ordered,_⟩ := at_nodes G free t j j.strictMono base nt rp rq bp bq a
    (fun _=>univ) (fun _=>univ) (fun _=>Filter.univ_mem) (fun _=>Filter.univ_mem) id id
  exact ⟨e,ordered⟩

end
end W19SeparatedOrdinalLadder
