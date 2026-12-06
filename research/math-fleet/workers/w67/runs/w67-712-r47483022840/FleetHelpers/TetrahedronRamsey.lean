import FleetHelpers.Codegree

/-! An explicit finite Ramsey threshold for independent sets in a tetrahedron-free family. -/

namespace FleetHelpers.TetrahedronRamsey

open Finset

variable {V : Type*} [DecidableEq V]

def Clique (r : V → V → Prop) (p : ℕ) (S : Finset V) : Prop :=
  ∃ C ⊆ S, C.card = p ∧ ∀ i ∈ C, ∀ j ∈ C, i ≠ j → r i j

private theorem mono {r : V → V → Prop} {p : ℕ} {S T : Finset V}
    (sub : S ⊆ T) (h : Clique r p S) : Clique r p T := by
  obtain ⟨C,cs,size,cl⟩ := h
  exact ⟨C,cs.trans sub,size,cl⟩

private theorem extend_clique {r : V → V → Prop} (sym : ∀ i j, r i j → r j i)
    {p : ℕ} {S T : Finset V} {a : V} (ha : a ∈ S) (ts : T ⊆ S.erase a)
    (out : ∀ i ∈ T, r a i) (h : Clique r p T) : Clique r (p+1) S := by
  obtain ⟨C,ct,size,cl⟩ := h
  have absent : a ∉ C := fun h => (mem_erase.mp (ts (ct h))).1 rfl
  refine ⟨insert a C,insert_subset ha (fun i hi => (mem_erase.mp (ts (ct hi))).2),
    by simp [absent,size],?_⟩
  intro i hi j hj ij
  rcases mem_insert.mp hi with rfl|u <;> rcases mem_insert.mp hj with rfl|v
  · exact (ij rfl).elim
  · exact out _ (ct v)
  · exact sym _ _ (out _ (ct u))
  · exact cl _ u _ v ij

/-- Elementary graph Ramsey with the deliberately loose bound 2^(p+q). -/
theorem graph (r : V → V → Prop) (sym : ∀ i j, r i j → r j i)
    (p q : ℕ) (S : Finset V) (size : 2^(p+q) ≤ S.card) :
    Clique r p S ∨ Clique (fun i j => ¬r i j) q S := by
  classical
  suffices aux : ∀ k p q, p+q=k → ∀ S : Finset V, 2^k ≤ S.card →
      Clique r p S ∨ Clique (fun i j => ¬r i j) q S by
    exact aux _ p q rfl S size
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p q total T large
    cases p with
    | zero => exact Or.inl ⟨∅,empty_subset _,card_empty,by simp⟩
    | succ p =>
      cases q with
      | zero => exact Or.inr ⟨∅,empty_subset _,card_empty,by simp⟩
      | succ q =>
        let times := p+q+1
        let half := 2^times
        have ksum : k = times+1 := by dsimp [times]; omega
        have cap : 2*half ≤ T.card := by
          simpa only [ksum,pow_succ,half,Nat.mul_comm 2] using large
        have hpos : 0 < half := pow_pos (by decide) _
        obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<T.card by omega)
        let U := T.erase a
        let L := U.filter (r a)
        let M := U.filter (fun i => ¬r a i)
        have counts : L.card+M.card = T.card-1 := by
          simpa only [L,M,U,card_erase_of_mem ha] using U.card_filter_add_card_filter_not (r a)
        have lU : L ⊆ T.erase a := filter_subset _ _
        have mU : M ⊆ T.erase a := filter_subset _ _
        have rem : T.erase a ⊆ T := erase_subset _ _
        by_cases many : half ≤ L.card
        · obtain hit|miss := ih times (by omega) p (q+1) (by dsimp [times]; omega) L many
          · exact Or.inl (extend_clique sym ha lU (fun _ h => (mem_filter.mp h).2) hit)
          · exact Or.inr (mono (lU.trans rem) miss)
        · have enough : half ≤ M.card := by omega
          obtain hit|miss := ih times (by omega) (p+1) q (by dsimp [times]; omega) M enough
          · exact Or.inl (mono (mU.trans rem) hit)
          · exact Or.inr (extend_clique (fun i j h u => h (sym j i u)) ha mU
              (fun _ h => (mem_filter.mp h).2) miss)

def threshold : ℕ → ℕ
  | 0 => 0
  | k+1 => 1+2^(k+1+threshold k)

def Independent (H : Finset (Finset V)) (B : Finset V) : Prop :=
  ∀ i ∈ B, ∀ j ∈ B, ∀ l ∈ B, ({i,j,l} : Finset V) ∉ H

private theorem distinct {H : Finset (Finset V)} (hu : H.IsUniform 3) {a b c : V}
    (h : ({a,b,c} : Finset V) ∈ H) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have size := hu _ h
  by_cases ab : a=b <;> by_cases ac : a=c <;> by_cases bc : b=c <;>
    simp_all [card_insert_of_notMem]

/-- A red link clique is independent, as a red ordinary triple would close a tetrahedron.
A blue link clique extends the recursively constructed independent set by the pivot. -/
theorem independent (H : Finset (Finset V)) (hu : H.IsUniform 3) (hf : ¬H.ContainsCompleteHypergraph 3 4)
    (k : ℕ) (S : Finset V) (size : threshold k ≤ S.card) :
    ∃ B ⊆ S, B.card=k ∧ Independent H B := by
  classical
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp [Independent]⟩
  | succ k ih =>
    have large : 1+2^(k+1+threshold k) ≤ S.card := size
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<S.card by omega)
    let U := S.erase a
    let r (i j : V) := ({a,i,j} : Finset V) ∈ H
    have sym (i j : V) (h : r i j) : r j i := by
      change ({a,j,i} : Finset V) ∈ H
      simpa only [r,pair_comm j i] using h
    have us : 2^(k+1+threshold k) ≤ U.card := by
      rw [show U.card=S.card-1 from card_erase_of_mem ha]
      omega
    obtain h|h := graph r sym (k+1) (threshold k) U us
    · obtain ⟨B,bu,sz,cl⟩ := h
      refine ⟨B,bu.trans (erase_subset _ _),sz,?_⟩
      intro i hi j hj l hl he
      obtain ⟨ij,il,jl⟩ := distinct hu he
      exact hf (FleetHelpers.Codegree.complete_of_four_triples
        (Ne.symm (mem_erase.mp (bu hi)).1) (Ne.symm (mem_erase.mp (bu hj)).1)
        (Ne.symm (mem_erase.mp (bu hl)).1) ij il jl
        (cl _ hi _ hj ij) (cl _ hi _ hl il) (cl _ hj _ hl jl) he)
    · obtain ⟨C,cu,cs,blue⟩ := h
      obtain ⟨B,bc,sz,old⟩ := ih C cs.ge
      have bs : B ⊆ S := bc.trans (cu.trans (erase_subset _ _))
      have absent : a ∉ B := fun u => (mem_erase.mp (cu (bc u))).1 rfl
      refine ⟨insert a B,insert_subset ha bs,by simp [absent,sz],?_⟩
      intro i hi j hj l hl he
      obtain ⟨ij,il,jl⟩ := distinct hu he
      rcases mem_insert.mp hi with hia|u
      · subst i
        rcases mem_insert.mp hj with hja|v
        · subst j
          exact ij rfl
        rcases mem_insert.mp hl with hla|w
        · subst l
          exact il rfl
        exact blue _ (bc v) _ (bc w) jl he
      rcases mem_insert.mp hj with hja|v
      · subst j
        rcases mem_insert.mp hl with hla|w
        · subst l
          exact jl rfl
        apply blue _ (bc u) _ (bc w) il
        change ({a,i,l} : Finset V) ∈ H
        simpa only [insert_comm i a] using he
      rcases mem_insert.mp hl with hla|w
      · subst l
        apply blue _ (bc u) _ (bc v) ij
        change ({a,i,j} : Finset V) ∈ H
        simpa only [pair_comm j a,insert_comm i a] using he
      exact old _ u _ v _ w he

end FleetHelpers.TetrahedronRamsey
