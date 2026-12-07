import FleetHelpers.RamseyReservoir

namespace FleetHelpers.RamseyReservoir

open Finset Combinatorics.Diagonal
variable {V : Type*} [DecidableEq V]

theorem build (c : Finset V → Bool) (steps : ℕ) (P T : Finset V)
    (away : Disjoint P T) (pair : PairStable c P T) (old : Covered c P T)
    (room : reserve steps P.card≤T.card) :
    ∃ Q⊆P∪T,∃ z∈T,z∉Q ∧ Q.card=P.card+steps ∧
      ∀ e⊆Q,e.card=3 → ∃ p⊆e,p.card=2 ∧ c (insert z p)=c e := by
  classical
  induction steps generalizing P T with
  | zero =>
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<T.card from room)
    exact ⟨P,Finset.subset_union_left,z,hz,fun hp => Finset.disjoint_left.mp away hp hz,
      by simp,fun e he card => old e he card z hz⟩
  | succ k ih =>
    have amount : 1+2^P.card*reserve k (P.card+1)≤T.card := room
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<T.card by omega)
    have fresh : x∉P := fun hp => Finset.disjoint_left.mp away hp hx
    obtain ⟨U,sub,sz,stable,covered⟩ := step c P T x hx away pair old
    have up : U⊆T := sub.trans (Finset.erase_subset _ _)
    have disj : Disjoint (insert x P) U := Finset.disjoint_left.mpr (by
      intro a ha hu
      rcases Finset.mem_insert.mp ha with eq|mem
      · subst a; exact (Finset.notMem_erase _ _) (sub hu)
      · exact Finset.disjoint_left.mp away mem (up hu))
    have xr := Finset.card_erase_of_mem hx
    have enough : 2^P.card*reserve k (P.card+1) ≤ 2^P.card*U.card := by omega
    have more : reserve k (insert x P).card≤U.card := by
      rw [Finset.card_insert_of_notMem fresh]
      exact Nat.le_of_mul_le_mul_left enough (by positivity)
    obtain ⟨Q,hQ,z,hz,out,count,property⟩ := ih (insert x P) U disj stable covered more
    refine ⟨Q,?_,z,up hz,out,?_,property⟩
    · intro a ha
      rcases Finset.mem_union.mp (hQ ha) with selected|remaining
      · rcases Finset.mem_insert.mp selected with eq|before
        · subst a; exact Finset.mem_union_right _ hx
        · exact Finset.mem_union_left _ before
      · exact Finset.mem_union_right _ (up remaining)
    · rw [Finset.card_insert_of_notMem fresh] at count
      omega

theorem graph_choose (a b : ℕ) : HasRamseyProperty ((a+b).choose a) (a+1) (b+1) := by
  induction a generalizing b with
  | zero => simpa using hasRamseyProperty_one_left (b+1)
  | succ a ih =>
    induction b with
    | zero => simpa using hasRamseyProperty_one_right (a+2)
    | succ b rec =>
      have pos : 1≤(a+(b+1)).choose a := Nat.choose_pos (by omega)
      have h := HasRamseyProperty.step (ih (b+1)) rec pos
      have id : ((a+1)+(b+1)).choose (a+1) =
          (a+(b+1)).choose a+((a+1)+b).choose (a+1) := by
        rw [show a+1+(b+1)=(a+b+1)+1 by omega,Nat.choose_succ_succ]
        rw [show a+(b+1)=a+b+1 by omega,show a+1+b=a+b+1 by omega]
      rw [id]
      exact h

theorem mono_triples {n : ℕ} (c : Finset (Fin n) → Bool) (U : Finset (Fin n))
    (room : reserve 21 0≤U.card) :
    (∃ S⊆U,S.card=4 ∧ ∀ e⊆S,e.card=3 → c e=false) ∨
    (∃ S⊆U,S.card=7 ∧ ∀ e⊆S,e.card=3 → c e=true) := by
  classical
  have pair : PairStable c ∅ U := by
    intro p sub sz
    have eq := Finset.subset_empty.mp sub
    simp [eq] at sz
  have inside : Covered c ∅ U := by
    intro e sub sz
    have eq := Finset.subset_empty.mp sub
    simp [eq] at sz
  obtain ⟨Q,hQ,z,hz,out,size,witness⟩ := build c 21 ∅ U (by simp) pair inside (by simpa using room)
  have qU : Q⊆U := by simpa using hQ
  have qs : 21≤Q.card := by simpa using size.ge
  have extend (S : Finset (Fin n)) (sub : S⊆Q) (b : Bool)
      (mono : ∀ p⊆S,p.card=2 → c (insert z p)=b) :
      ∀ e⊆insert z S,e.card=3 → c e=b := by
    intro e he three
    by_cases mem : z∈e
    · let p := e.erase z
      have two : p.card=2 := by dsimp [p]; rw [Finset.card_erase_of_mem mem,three]
      have pS : p⊆S := by
        intro v hv
        obtain ⟨ne,inc⟩ := Finset.mem_erase.mp hv
        exact (Finset.mem_insert.mp (he inc)).resolve_left ne
      simpa [p,Finset.insert_erase mem] using mono p pS two
    · have eS : e⊆S := by
        intro v hv
        exact (Finset.mem_insert.mp (he hv)).resolve_left (fun eq => mem (eq ▸ hv))
      obtain ⟨p,pe,two,eq⟩ := witness e (eS.trans sub) three
      exact eq.symm.trans (mono p (pe.trans eS) two)
  have graph : HasRamseyProperty 21 3 6 := graph_choose 2 5
  rcases graph (fun p => c (insert z p)) Q qs with ⟨S,sub,sz,mono⟩|⟨S,sub,sz,mono⟩
  · exact Or.inl ⟨insert z S,Finset.insert_subset hz (sub.trans qU),
      by rw [Finset.card_insert_of_notMem (fun h => out (sub h)),sz],extend S sub false mono⟩
  · exact Or.inr ⟨insert z S,Finset.insert_subset hz (sub.trans qU),
      by rw [Finset.card_insert_of_notMem (fun h => out (sub h)),sz],extend S sub true mono⟩

theorem reservoir_power : reserve 21 0≤2^231 := by decide

end FleetHelpers.RamseyReservoir
