import RamseySplitTrace

namespace Erdos77SplitTrace

open Finset SimpleGraph

def AvoidsOn {V : Type*} (G : SimpleGraph V) (M : Finset V) (k l : ℕ) : Prop :=
  (∀ C ⊆ M,¬G.IsNClique k C) ∧ (∀ C ⊆ M,¬Gᶜ.IsNClique l C)

/-- Extract the old nearly maximal clique from a newly forbidden one. -/
private theorem remove_new_vertex {V : Type*} [DecidableEq V] (G : SimpleGraph V) (M C : Finset V)
    (k : ℕ) (v : V) (old : ∀ P ⊆ M,¬G.IsNClique k P)
    (newC : C ⊆ insert v M) (hit : G.IsNClique k C) :
    ∃ P ⊆ M,G.IsNClique (k-1) P ∧ ∀ x∈P,G.Adj v x := by
  classical
  have hv : v∈C := by
    by_contra no
    apply old C _ hit
    intro x hx
    exact (Finset.mem_insert.mp (newC hx)).resolve_left (fun eq => no (eq ▸ hx))
  refine ⟨C.erase v,?_,hit.erase_of_mem hv,?_⟩
  · intro x hx
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
    exact (Finset.mem_insert.mp (newC mem)).resolve_left ne
  · intro x hx
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
    exact hit.isClique hv mem ne.symm

/-- Inclusion maximality of an old avoiding subset supplies a common
red or blue top-clique witness to every single outside vertex. -/
theorem outside_old_witness {V : Type*} [DecidableEq V] (G : SimpleGraph V) (M : Finset V)
    (k l : ℕ) (old : AvoidsOn G M k l)
    (maximal : ∀ v∉M,¬AvoidsOn G (insert v M) k l) (v : V) (hv : v∉M) :
    (∃ P ⊆ M,G.IsNClique (k-1) P ∧ ∀ x∈P,G.Adj v x) ∨
    (∃ Q ⊆ M,Gᶜ.IsNClique (l-1) Q ∧ ∀ x∈Q,Gᶜ.Adj v x) := by
  classical
  by_contra blocked
  apply maximal v hv
  constructor
  · intro C sub hit
    obtain ⟨P,hP,cl,adj⟩ := remove_new_vertex G M C k v old.1 sub hit
    exact blocked (Or.inl ⟨P,hP,cl,adj⟩)
  · intro C sub hit
    obtain ⟨Q,hQ,cl,adj⟩ := remove_new_vertex Gᶜ M C l v old.2 sub hit
    exact blocked (Or.inr ⟨Q,hQ,cl,adj⟩)

private theorem common_outside_is_opposite {V : Type*} (G : SimpleGraph V)
    (P S : Finset V) (k : ℕ) (hP : G.IsNClique (k-1) P)
    (cross : ∀ a∈P,∀ v∈S,G.Adj a v) (free : G.CliqueFree (k+1)) :
    Gᶜ.IsClique (S : Set V) := by
  classical
  intro x hx y hy ne
  refine ⟨ne,?_⟩
  intro edge
  have redPair : G.IsNClique 2 {x,y} := by
    exact ⟨by simpa [ne] using edge,by simp [ne]⟩
  have sub : ({x,y} : Finset V) ⊆ S := by simpa using And.intro hx hy
  exact Erdos77Common.no_clique_subset_common
    (free.mono (show k+1≤k-1+2 by omega)) hP cross {x,y} sub redPair

/-- All outside vertices sharing the same trace on an inclusion-maximal
old avoiding set form a clique of one color in the actual larger graph. -/
theorem maximal_trace_homogeneous {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M S : Finset V) (k l : ℕ)
    (old : AvoidsOn G M k l) (maximal : ∀ v∉M,¬AvoidsOn G (insert v M) k l)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (l+1)) :
    G.IsClique (cell G M S : Set V) ∨ Gᶜ.IsClique (cell G M S : Set V) := by
  classical
  by_cases occ : (cell G M S).Nonempty
  · obtain ⟨v,hv⟩ := occ
    have info := Finset.mem_filter.mp hv
    have out := (Finset.mem_sdiff.mp info.1).2
    have same (u : V) (hu : u∈cell G M S) (x : V) (hx : x∈M) : G.Adj v x ↔ G.Adj u x := by
      have eq : trace G M v=trace G M u := info.2.trans (Finset.mem_filter.mp hu).2.symm
      have mem := congrArg (fun F : Finset V => x∈F) eq
      simpa [trace,hx] using (Iff.of_eq mem)
    rcases outside_old_witness G M k l old maximal v out with ⟨P,hP,cl,adj⟩|⟨Q,hQ,cl,adj⟩
    · right
      exact common_outside_is_opposite G P (cell G M S) k cl
        (fun x hx u hu => ((same u hu x (hP hx)).mp (adj x hx)).symm) red
    · left
      have h := common_outside_is_opposite Gᶜ Q (cell G M S) l cl
        (fun x hx u hu => by
          have apart : x≠u := fun eq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 (eq ▸ hQ hx)
          refine ⟨apart,?_⟩
          intro edge
          exact (adj x hx).2 ((same u hu x (hQ hx)).mpr edge.symm)) blue
      simpa only [compl_compl] using h
  · rw [Finset.not_nonempty_iff_eq_empty.mp occ]
    simp

open scoped Classical in
/-- Every maximal old avoiding core yields an unconditional profile
count, with linear rather than Ramsey-sized capacity in each fiber. -/
theorem maximal_trace_diversity {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Finset V)
    (k l : ℕ) (old : AvoidsOn G M k l) (maximal : ∀ v∉M,¬AvoidsOn G (insert v M) k l)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (l+1)) :
    let O:=Finset.univ \ M
    O.card ≤ (O.image (trace G M)).card * max k l := by
  classical
  let O:=Finset.univ \ M
  change O.card≤(O.image (trace G M)).card*max k l
  have bounded (S : Finset V) : (cell G M S).card≤max k l := by
    by_contra! big
    rcases maximal_trace_homogeneous G M S k l old maximal red blue with hr|hb
    · exact (red.mono (show k+1≤(cell G M S).card by omega)) (cell G M S) ⟨hr,rfl⟩
    · exact (blue.mono (show l+1≤(cell G M S).card by omega)) (cell G M S) ⟨hb,rfl⟩
  calc
    O.card = ∑ S∈O.image (trace G M),(cell G M S).card := Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _S∈O.image (trace G M),max k l := Finset.sum_le_sum (fun S _ => bounded S)
    _ = _ := by simp

private theorem exists_maximal_old {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k l : ℕ) (hk : 0<k) (hl : 0<l) :
    ∃ M : Finset V,AvoidsOn G M k l ∧ ∀ v∉M,¬AvoidsOn G (insert v M) k l := by
  classical
  let A := (Finset.univ : Finset (Finset V)).filter (fun S => AvoidsOn G S k l)
  have empty : AvoidsOn G ∅ k l := by
    constructor <;> intro C sub hit <;>
      have eq : C=∅ := Finset.subset_empty.mp sub <;>
      have hs := hit.card_eq <;> rw [eq,Finset.card_empty] at hs <;> omega
  have ne : A.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,empty⟩⟩
  obtain ⟨M,hm,best⟩ := Finset.exists_max_image A Finset.card ne
  refine ⟨M,(Finset.mem_filter.mp hm).2,?_⟩
  intro v outside valid
  have count := best (insert v M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,valid⟩)
  rw [Finset.card_insert_of_notMem outside] at count
  omega

open scoped Classical in
/-- Every genuine next-order critical graph has such an old avoiding
subset. Its canonical adjacent increment is paid for by distinct traces,
each containing at most k vertices of the same monochromatic clique. -/
theorem canonical_adjacent_traces (k : ℕ) (hk : 0<k) :
    ∃ (G : SimpleGraph (Fin (diagonalRamsey (k+1)-1)))
      (M : Finset (Fin (diagonalRamsey (k+1)-1))),
      AvoidsOn G M k k ∧ (∀ v∉M,¬AvoidsOn G (insert v M) k k) ∧
      diagonalRamsey (k+1) ≤ diagonalRamsey k +
        ((Finset.univ \ M).image (trace G M)).card*k := by
  classical
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_critical_graph (k:=k+1) (by omega)
  obtain ⟨M,old,top⟩ := exists_maximal_old G k k hk hk
  refine ⟨G,M,old,top,?_⟩
  have size : M.card<diagonalRamsey k := by
    by_contra! large
    rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k k M large with
      ⟨C,sub,hit⟩|⟨C,sub,hit⟩
    · exact old.1 C sub hit
    · exact old.2 C sub hit
  have bound := maximal_trace_diversity G M k k old top red blue
  simp only [max_self] at bound
  have card : M.card≤diagonalRamsey (k+1)-1 := by simpa using Finset.card_le_univ M
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at bound
  have pos := Erdos77Bounds.le_diagonalRamsey (k+1)
  omega

end Erdos77SplitTrace

#print axioms Erdos77SplitTrace.outside_old_witness
#print axioms Erdos77SplitTrace.maximal_trace_homogeneous
#print axioms Erdos77SplitTrace.maximal_trace_diversity
#print axioms Erdos77SplitTrace.canonical_adjacent_traces
