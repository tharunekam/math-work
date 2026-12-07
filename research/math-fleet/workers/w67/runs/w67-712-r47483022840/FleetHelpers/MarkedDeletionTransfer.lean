import FleetHelpers.ElevenHoleTransfer

namespace FleetHelpers.MarkedDeletionTransfer
open Finset FleetHelpers.ElevenHoleTransfer
variable {V : Type*} [DecidableEq V]

def top (H : Finset (Finset V)) (S : Finset V) (m : ℕ) :=
  S.filter (fun v=>(induced H (S.erase v)).card=m)

def Independent (H : Finset (Finset V)) (c : V) (O : Finset V) : Prop :=
  ∀ a∈O,∀ b∈O,a≠b → ({c,a,b} : Finset V)∉H

def Bounded (H : Finset (Finset V)) (S : Finset V) (k : ℕ) : Prop :=
  ∀ c∈S,∀ O⊆S,c∉O → Independent H c O → O.card≤k

theorem top_count (H : Finset (Finset V)) (S : Finset V) (m : ℕ)
    (uniform : ∀ t∈H,t.card=3) (positive : 0<m)
    (cap : ∀ v∈S,(induced H (S.erase v)).card≤m) :
    (induced H S).card*(S.card-3)≤S.card*(m-1)+(top H S m).card := by
  classical
  rw [← deletion_sum H S uniform]
  calc
    _ ≤ ∑ v∈S,((m-1)+(if (induced H (S.erase v)).card=m then 1 else 0)) := by
      apply sum_le_sum
      intro v hv
      have av := cap v hv
      by_cases eq : (induced H (S.erase v)).card=m
      · rw [if_pos eq,eq]
        omega
      · rw [if_neg eq]
        omega
    _ = _ := by simp [sum_add_distrib,sum_boole,top]

theorem same_bound (H : Finset (Finset V)) (S : Finset V) (m k : ℕ)
    (many : k+2<(top H S m).card)
    (local : ∀ v∈top H S m,Bounded H (S.erase v) k) : Bounded H S k := by
  classical
  intro c hc O sub co ind
  by_contra! big
  obtain ⟨T,tO,tc⟩ := exists_subset_card_eq (show k+1≤O.card by omega)
  have hct : c∉T := fun h=>co (tO h)
  have pick : ∃ v∈top H S m,v∉insert c T := by
    by_contra! none
    have h := card_le_card (show top H S m⊆insert c T from none)
    rw [card_insert_of_notMem hct,tc] at h
    omega
  obtain ⟨v,hv,outside⟩ := pick
  have cv : c≠v := by rintro rfl; exact outside (mem_insert_self _ _)
  have vt : v∉T := fun h=>outside (mem_insert_of_mem h)
  have fit : T⊆S.erase v := by
    intro a ha
    exact mem_erase.mpr ⟨by rintro rfl;exact vt ha,sub (tO ha)⟩
  have bound := local v hv c (mem_erase.mpr ⟨cv,hc⟩) T fit hct
    (fun a ha b hb neq=>ind a (tO ha) b (tO hb) neq)
  omega

theorem plus_one (H : Finset (Finset V)) (S : Finset V) (m k : ℕ)
    (many : 1<(top H S m).card)
    (local : ∀ v∈top H S m,Bounded H (S.erase v) k) : Bounded H S (k+1) := by
  classical
  intro c hc O sub co ind
  have pick : ∃ v∈top H S m,v≠c := by
    by_contra! none
    have h := card_le_card (show top H S m⊆{c} from fun v hv=>by simpa using none v hv)
    simp at h
    omega
  obtain ⟨v,hv,vc⟩ := pick
  have fit : O.erase v⊆S.erase v := by
    intro a ha
    exact mem_erase.mpr ⟨(mem_erase.mp ha).1,sub (mem_erase.mp ha).2⟩
  have bound := local v hv c (mem_erase.mpr ⟨Ne.symm vc,hc⟩) (O.erase v) fit
    (fun h=>co (mem_of_mem_erase h))
    (fun a ha b hb neq=>ind a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) neq)
  by_cases vo : v∈O
  · rw [card_erase_of_mem vo] at bound
    omega
  · rw [erase_eq_of_notMem vo] at bound
    omega

/-- A marked row larger than the local bound must meet every top deletion
either at its centre or in its destination set. -/
theorem top_subset (H : Finset (Finset V)) (S O : Finset V) (m k : ℕ) (c : V)
    (hc : c∈S) (sub : O⊆S) (co : c∉O) (ind : Independent H c O) (large : k<O.card)
    (local : ∀ v∈top H S m,Bounded H (S.erase v) k) : top H S m⊆insert c O := by
  classical
  intro v hv
  by_contra out
  have cv : c≠v := by rintro rfl;exact out (mem_insert_self _ _)
  have vo : v∉O := fun h=>out (mem_insert_of_mem h)
  have fit : O⊆S.erase v := by
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; exact vo hi,sub hi⟩
  exact (Nat.not_lt_of_ge (local v hv c (mem_erase.mpr ⟨cv,hc⟩) O fit co ind)) large

theorem unique_large_centre_on_top (H : Finset (Finset V)) (S : Finset V)
    (m k : ℕ) (r : V→Finset V) (local : ∀ v∈top H S m,Bounded H (S.erase v) k)
    (asym : ∀ i j,j∈r i → i∉r j)
    (dest : ∀ i∈S,r i⊆S) (ind : ∀ i∈S,Independent H i (r i))
    (a b : V) (ha : a∈top H S m) (hb : b∈top H S m)
    (bigA : k<(r a).card) (bigB : k<(r b).card) : a=b := by
  classical
  by_contra ne
  have aS : a∈S := (mem_filter.mp ha).1
  have bS : b∈S := (mem_filter.mp hb).1
  have aloop : a∉r a := fun h=>asym a a h h
  have bloop : b∉r b := fun h=>asym b b h h
  have ab := top_subset H S (r a) m k a aS (dest a aS) aloop (ind a aS) bigA local hb
  have ba := top_subset H S (r b) m k b bS (dest b bS) bloop (ind b bS) bigB local ha
  exact asym a b ((mem_insert.mp ab).resolve_left (Ne.symm ne)) ((mem_insert.mp ba).resolve_left ne)

theorem fifteen (H : Finset (Finset V)) (S : Finset V) (uniform : ∀ t∈H,t.card=3)
    (n : S.card=15) (e : (induced H S).card=272)
    (cap : ∀ v∈S,(induced H (S.erase v)).card≤218)
    (local : ∀ v∈top H S 218,Bounded H (S.erase v) 6) : Bounded H S 6 := by
  have h := top_count H S 218 uniform (by decide) cap
  rw [n,e] at h
  apply same_bound H S 218 6 _ local
  omega

theorem sixteen (H : Finset (Finset V)) (S : Finset V) (uniform : ∀ t∈H,t.card=3)
    (n : S.card=16) (e : (induced H S).card=334)
    (cap : ∀ v∈S,(induced H (S.erase v)).card≤272)
    (local : ∀ v∈top H S 272,Bounded H (S.erase v) 6) : Bounded H S 7 := by
  have h := top_count H S 272 uniform (by decide) cap
  rw [n,e] at h
  apply plus_one H S 272 6 _ local
  omega

end FleetHelpers.MarkedDeletionTransfer
