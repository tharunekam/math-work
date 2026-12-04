/- SPDX-License-Identifier: Apache-2.0 -/
import W19InducedHalfGraph

namespace W19MonotoneHalfGraph
open W19StableUltrafilter W19InducedHalfGraph Filter Set
universe u
variable {V : Type u}

/-- The embedding has the provided functions as its two actual sides. -/
private theorem embed (G : SimpleGraph V) (free : G.CliqueFree 3) (a b : ℕ→V)
    (ai : Function.Injective a) (bi : Function.Injective b)
    (matrix : ∀ i j,G.Adj (a i) (b j) ↔ i≤j) :
    ∃ e : ladder ↪g G,(∀ i,e (.inl i)=a i) ∧ (∀ i,e (.inr i)=b i) := by
  have left (i j : ℕ) : ¬G.Adj (a i) (a j) := by
    intro adj
    exact G.isIndepSet_neighborSet_of_triangleFree free (b (max i j))
      ((matrix i _).2 (le_max_left ..)).symm ((matrix j _).2 (le_max_right ..)).symm adj.ne adj
  have right (i j : ℕ) : ¬G.Adj (b i) (b j) := by
    intro adj
    exact G.isIndepSet_neighborSet_of_triangleFree free (a 0)
      ((matrix 0 i).2 (Nat.zero_le _)) ((matrix 0 j).2 (Nat.zero_le _)) adj.ne adj
  have disj (i j : ℕ) : a i≠b j := fun eq => right j i (eq ▸ (matrix i i).2 le_rfl)
  let f : ℕ⊕ℕ → V := Sum.elim a b
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (ai eq)
    · exact (disj i j eq).elim
    · exact (disj j i eq.symm).elim
    · exact congrArg Sum.inr (bi eq)
  have rel (i j : ℕ⊕ℕ) : G.Adj (f i) (f j) ↔ ladder.Adj i j := by
    rcases i with i|i <;> rcases j with j|j
    · exact iff_false_intro (left i j)
    · exact matrix i j
    · exact (G.adj_comm _ _).trans (matrix j i)
    · exact iff_false_intro (right i j)
  exact ⟨⟨⟨f,inj⟩,fun {i j}=>rel i j⟩,fun _=>rfl,fun _=>rfl⟩

/-- The two directions, locations, strict tails, and stagewise requirements are independent.
Only finitely many large sets are ever intersected. -/
theorem within [Preorder V] (G : SimpleGraph V) (free : G.CliqueFree 3) (F D : Ultrafilter V)
    (yes : Lift G F D) (no : ¬Lift G D F) (A B : Set V) (hA : A∈F) (hB : B∈D)
    (tailA : ∀ a∈A,Ioi a∈F) (tailB : ∀ b∈B,Ioi b∈D)
    (sL sR : ℕ→Set V) (hL : ∀ n,sL n∈F) (hR : ∀ n,sR n∈D) :
    ∃ e : ladder ↪g G,StrictMono (fun i=>e (.inl i)) ∧ StrictMono (fun i=>e (.inr i)) ∧
      ∀ n,e (.inl n)∈A ∧ e (.inr n)∈B ∧ e (.inl n)∈sL n ∧ e (.inr n)∈sR n := by
  classical
  let P (p : ℕ×V×V) := p.2.1∈A ∧ p.2.2∈B ∧ G.neighborSet p.2.1∈D ∧
    (G.neighborSet p.2.2)ᶜ∈F ∧ G.Adj p.2.1 p.2.2 ∧
    ∀ j≤p.1,p.2.1∈sL j ∧ p.2.2∈sR j
  let r (p q : ℕ×V×V) := p.1<q.1 ∧ p.2.1<q.2.1 ∧ p.2.2<q.2.2 ∧
    G.Adj p.2.1 q.2.2 ∧ ¬G.Adj q.2.1 p.2.2
  have left : ∀ᶠ a in (F : Filter V),G.neighborSet a∈D := yes
  have right : ∀ᶠ b in (D : Filter V),(G.neighborSet b)ᶜ∈F :=
    (show ∀ᶠ b in (D : Filter V),G.neighborSet b∉F from
      Ultrafilter.compl_mem_iff_notMem.mpr no).mono (fun _ hb=>Ultrafilter.compl_mem_iff_notMem.mpr hb)
  obtain ⟨f,hf,links⟩ := exists_seq_of_forall_finset_exists P r (by
    intro s past
    let k := s.sup Prod.fst+1
    have bound (p : ℕ×V×V) (hp : p∈s) : p.1<k :=
      Nat.lt_succ_of_le (Finset.le_sup (f:=Prod.fst) hp)
    have reqL : ∀ᶠ a in (F : Filter V),∀ j∈Finset.range (k+1),a∈sL j :=
      (eventually_all_finset _).mpr (fun j _=>hL j)
    have reqR : ∀ᶠ b in (D : Filter V),∀ j∈Finset.range (k+1),b∈sR j :=
      (eventually_all_finset _).mpr (fun j _=>hR j)
    have far : ∀ᶠ a in (F : Filter V),∀ p∈s,p.2.1<a ∧ ¬G.Adj p.2.2 a := by
      apply (eventually_all_finset _).mpr
      intro p hp
      exact (show ∀ᶠ a in (F : Filter V),p.2.1<a from tailA _ (past p hp).1).and (past p hp).2.2.2.1
    have near : ∀ᶠ b in (D : Filter V),∀ p∈s,p.2.2<b ∧ G.Adj p.2.1 b := by
      apply (eventually_all_finset _).mpr
      intro p hp
      exact (show ∀ᶠ b in (D : Filter V),p.2.2<b from tailB _ (past p hp).2.1).and (past p hp).2.2.1
    have locA : ∀ᶠ a in (F : Filter V), a∈A := hA
    have locB : ∀ᶠ b in (D : Filter V), b∈B := hB
    obtain ⟨a,inA,ag,sa,far⟩ := (locA.and (left.and (reqL.and far))).exists
    have ag' : ∀ᶠ b in (D : Filter V),G.Adj a b := ag
    obtain ⟨b,inB,bg,ab,sb,near⟩ := (locB.and (right.and (ag'.and (reqR.and near)))).exists
    refine ⟨(k,a,b),⟨inA,inB,ag,bg,ab,fun j hj => ?_⟩,fun p hp=>?_⟩
    · have mem : j∈Finset.range (k+1) := Finset.mem_range.mpr (by omega)
      exact ⟨sa j mem,sb j mem⟩
    · exact ⟨bound p hp,(far p hp).1,(near p hp).1,(near p hp).2,fun h=>(far p hp).2 h.symm⟩)
  let a (i : ℕ) := (f i).2.1
  let b (i : ℕ) := (f i).2.2
  have monoA : StrictMono a := fun i j h=>(links i j h).2.1
  have monoB : StrictMono b := fun i j h=>(links i j h).2.2.1
  have ordered : StrictMono (fun i=>(f i).1) := fun i j h=>(links i j h).1
  have matrix (i j : ℕ) : G.Adj (a i) (b j) ↔ i≤j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact iff_of_true (links i j lt).2.2.2.1 lt.le
    · subst j
      exact iff_of_true (hf i).2.2.2.2.1 le_rfl
    · exact iff_of_false (links j i gt).2.2.2.2 (Nat.not_le_of_gt gt)
  obtain ⟨e,ea,eb⟩ := embed G free a b monoA.injective monoB.injective matrix
  refine ⟨e,?_,?_,?_⟩
  · simpa only [ea] using monoA
  · simpa only [eb] using monoB
  · intro n
    rw [ea,eb]
    exact ⟨(hf n).1,(hf n).2.1,(hf n).2.2.2.2.2 n (ordered.id_le n)⟩

end W19MonotoneHalfGraph
