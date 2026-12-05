import MarkedVertex

/-! The signed marked chart detects the complete preceding layer already on the input. -/
namespace W112.InitialMarkedRank
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

/-- Binary full row rank, stated without a matrix encoding: every nonempty set of
marked coordinates has an odd coefficient on an actual old present chamber. -/
def Full {m : ℕ} (X C : Family m) (n : ℕ) (v : Fin m) : Prop :=
  ∀ W : Family m,(∀ r∈W,r.card=n-1 ∧ v∉r ∧ insert v r∈C) → W.Nonempty →
    ∃ T : Face m,T.card=n ∧ T∈X ∧ v∉T ∧ (W.filter (· ⊆ T)).card%2=1

def Cover {m : ℕ} (X : Family m) (n : ℕ) : Prop :=
  ∀ e∈missing X n,∃ (C : Family m) (v : Fin m),
    e∈C ∧ W112.StoppingComponents.Isolated C X n ∧ Full X C n v

theorem full_of_complete {m n : ℕ} {X C : Family m} (v : Fin m) (hn : 2≤n)
    (ac : Acyclic X) (complete : ∀ q : Face m,q.card=n-1 → q∈X) (sub : C⊆missing X n) :
    Full X C n v := by
  classical
  intro W coords nonempty
  apply W112.MarkedVertex.odd_present_row hn ac complete _ nonempty
  intro r wr
  obtain ⟨dr,vr,yes⟩ := coords r wr
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dr,vr,(Finset.mem_filter.mp (sub yes)).2.2⟩

private theorem marked_star_even {m n : ℕ} (q T : Face m) (v : Fin m) (hn : 2≤n)
    (dq : q.card=n-1) (vq : v∈q) (away : v∉T) (dt : T.card=n) :
    (((qᶜ.image (fun j => insert j (q.erase v))).filter (· ⊆ T)).card)%2=0 := by
  classical
  let s := q.erase v
  have ds : s.card=n-2 := by change (q.erase v).card=_; rw [Finset.card_erase_of_mem vq,dq]; omega
  change (((qᶜ.image (fun j => insert j s)).filter (· ⊆ T)).card)%2=0
  by_cases st : s⊆T
  · have shape : (qᶜ.image (fun j => insert j s)).filter (· ⊆ T)=(T\s).image (fun j => insert j s) := by
      ext t
      constructor
      · intro hr
        obtain ⟨hi,inside⟩ := Finset.mem_filter.mp hr
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        have js : j∉s := fun h => (Finset.mem_compl.mp hj) (Finset.mem_of_mem_erase h)
        exact Finset.mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨inside (Finset.mem_insert_self _ _),js⟩,rfl⟩
      · intro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨jt,js⟩ := Finset.mem_sdiff.mp hj
        have jv : j≠v := fun eq => away (eq ▸ jt)
        have jq : j∉q := fun h => js (Finset.mem_erase.mpr ⟨jv,h⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_compl.mpr jq,rfl⟩,Finset.insert_subset jt st⟩
    have injection : Set.InjOn (fun j => insert j s) (↑(T\s) : Set (Fin m)) := by
      intro i hi j _ eq
      change insert i s=insert j s at eq
      have hit : i∈insert j s := by rw [←eq]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp hit).resolve_right (Finset.mem_sdiff.mp hi).2
    rw [shape,Finset.card_image_of_injOn injection,Finset.card_sdiff_of_subset st,dt,ds]
    omega
  · have empty : (qᶜ.image (fun j => insert j s)).filter (· ⊆ T)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨old,inside⟩ := Finset.mem_filter.mp ht
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp old
      exact st ((Finset.subset_insert j s).trans inside)
    rw [empty]
    rfl

/-- A cover by full-rank initially marked charts forces the preceding layer to
be present without acyclicity or maximality assumptions. -/
theorem complete_of_cover {m n : ℕ} {X : Family m} (hn : 2≤n) (room : n≤ m)
    (complex : IsComplex X) (cert : Cover X n) (q : Face m) (dq : q.card=n-1) : q∈X := by
  classical
  by_contra out
  have pos : 0<qᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,dq]; omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp pos
  have uq := Finset.mem_compl.mp hu
  have old (j : Fin m) (jq : j∉q) : insert j q∈missing X n := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem jq,dq]; omega,fun yes =>
      out (complex.2 _ yes q (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _))⟩
  obtain ⟨C,v,base,closed,full⟩ := cert (insert u q) (old u uq)
  have star (j : Fin m) (jq : j∉q) : insert j q∈C := by
    apply closed.2 _ base _ (old j jq)
    have subset : insert u q ∪ insert j q ⊆ insert j (insert u q) :=
      Finset.union_subset (Finset.subset_insert _ _) (Finset.insert_subset (Finset.mem_insert_self _ _)
        ((Finset.subset_insert u q).trans (Finset.subset_insert _ _)))
    have le_ := Finset.card_le_card subset
    have upper := Finset.card_insert_le j (insert u q)
    rw [Finset.card_insert_of_notMem uq,dq] at upper
    omega
  by_cases vq : v∈q
  · let W := qᶜ.image (fun j => insert j (q.erase v))
    have coords (r : Face m) (hr : r∈W) : r.card=n-1 ∧ v∉r ∧ insert v r∈C := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
      have jq := Finset.mem_compl.mp hj
      have js : j∉q.erase v := fun h => jq (Finset.mem_of_mem_erase h)
      refine ⟨?_,?_,?_⟩
      · rw [Finset.card_insert_of_notMem js,Finset.card_erase_of_mem vq,dq]
        omega
      · intro hit
        exact (Finset.mem_insert.mp hit).elim (fun eq => jq (eq ▸ vq)) (Finset.notMem_erase _ _)
      · rw [Finset.insert_comm,Finset.insert_erase vq]
        exact star j jq
    have occupied : W.Nonempty := ⟨_,Finset.mem_image.mpr ⟨u,hu,rfl⟩⟩
    obtain ⟨T,dt,_,away,odd⟩ := full W coords occupied
    have even := marked_star_even q T v hn dq vq away dt
    change (((qᶜ.image (fun j => insert j (q.erase v))).filter (· ⊆ T)).card)%2=1 at odd
    omega
  · have coords (r : Face m) (hr : r∈({q} : Family m)) : r.card=n-1 ∧ v∉r ∧ insert v r∈C := by
      obtain rfl := Finset.mem_singleton.mp hr
      exact ⟨dq,vq,star v vq⟩
    obtain ⟨T,_dt,yes,_away,odd⟩ := full {q} coords (Finset.singleton_nonempty q)
    by_cases inside : q⊆T
    · exact out (complex.2 _ yes q (Finset.card_pos.mp (by omega)) inside)
    · change ((({q} : Family m).filter (· ⊆ T)).card)%2=1 at odd
      have pos' : 0<(({q} : Family m).filter (· ⊆ T)).card := by omega
      obtain ⟨s,hs⟩ := Finset.card_pos.mp pos'
      obtain ⟨sing,sub⟩ := Finset.mem_filter.mp hs
      obtain rfl := Finset.mem_singleton.mp sing
      exact inside sub

/-- Exact binary characterization for the registered acyclic input. -/
theorem cover_iff_previous_complete {m n : ℕ} {X : Family m} (hn : 2≤n)
    (room : n≤ m) (complex : IsComplex X) (ac : Acyclic X) :
    Cover X n ↔ ∀ q : Face m,q.card=n-1 → q∈X := by
  refine ⟨complete_of_cover hn room complex,?_⟩
  intro complete e he
  let v : Fin m := ⟨0,by omega⟩
  exact ⟨missing X n,v,he,⟨Finset.Subset.rfl,fun _ _ _ ht _ => ht⟩,
    full_of_complete v hn ac complete Finset.Subset.rfl⟩

#print axioms W112.InitialMarkedRank.cover_iff_previous_complete

end W112.InitialMarkedRank
