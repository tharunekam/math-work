import Mathlib

/-! Auxiliary finite rank statements for the ambient-critical doubled fan.
No claim about the asymptotic Ramsey constant. The six finsets encode
the six slot vertex classes, and u,v are zero-one endpoint indicators. -/

namespace Erdos165.TightGainUncrossing

variable {ι β γ : Type*} [DecidableEq ι] [DecidableEq β] [DecidableEq γ]

/-- The overlap law, with the one-unit terminal-gain exception ε. -/
theorem tight_overlap (J K : Finset ι) (B C : Finset β) (U V : Finset γ)
    (ε : ℕ)
    (hJ : 3 * J.card = 3 * B.card + U.card)
    (hK : 3 * K.card = 3 * C.card + V.card)
    (hUnion : 3 * (J ∪ K).card ≤ 3 * (B ∪ C).card + (U ∪ V).card + ε) :
    3 * (B ∩ C).card + (U ∩ V).card ≤ 3 * (J ∩ K).card + ε := by
  have h1 := Finset.card_union_add_card_inter J K
  have h2 := Finset.card_union_add_card_inter B C
  have h3 := Finset.card_union_add_card_inter U V
  omega

/-- Exact uncrossing on a fixed independent exterior set missing a fan
vertex. BI and UI are the actual neighbor pools of the intersection;
the two subset assumptions are automatic for coverage functions. -/
theorem tight_uncrossing (J K : Finset ι) (B C BI : Finset β)
    (U V UI : Finset γ)
    (hJ : 3 * J.card = 3 * B.card + U.card)
    (hK : 3 * K.card = 3 * C.card + V.card)
    (hBI : BI ⊆ B ∩ C) (hUI : UI ⊆ U ∩ V)
    (hUnion : 3 * (J ∪ K).card ≤ 3 * (B ∪ C).card + (U ∪ V).card)
    (hInter : 3 * (J ∩ K).card ≤ 3 * BI.card + UI.card) :
    3 * (J ∪ K).card = 3 * (B ∪ C).card + (U ∪ V).card ∧
    3 * (J ∩ K).card = 3 * BI.card + UI.card ∧
    BI = B ∩ C ∧ UI = U ∩ V := by
  have h1 := Finset.card_union_add_card_inter J K
  have h2 := Finset.card_union_add_card_inter B C
  have h3 := Finset.card_union_add_card_inter U V
  have h4 := Finset.card_le_card hBI
  have h5 := Finset.card_le_card hUI
  exact ⟨by omega, by omega, Finset.eq_of_subset_of_card_le hBI (by omega),
    Finset.eq_of_subset_of_card_le hUI (by omega)⟩

/-- Disjoint exterior blocks cannot share support vertices, even in
the terminal case. Their fan-neighbor overlap is at most ε. -/
theorem disjoint_tight_overlap (J K : Finset ι) (B C : Finset β)
    (U V : Finset γ) (ε : ℕ) (he : ε ≤ 1) (hdis : Disjoint J K)
    (hJ : 3 * J.card = 3 * B.card + U.card)
    (hK : 3 * K.card = 3 * C.card + V.card)
    (hUnion : 3 * (J ∪ K).card ≤ 3 * (B ∪ C).card + (U ∪ V).card + ε) :
    (B ∩ C).card = 0 ∧ (U ∩ V).card ≤ ε := by
  have h := tight_overlap J K B C U V ε hJ hK hUnion
  have hz : J ∩ K = ∅ := by
    ext i
    simp only [Finset.mem_inter]
    constructor
    · intro hi
      exact False.elim ((Finset.disjoint_left.mp hdis) hi.1 hi.2)
    · intro hi
      exact False.elim (by simpa using hi)
  rw [hz, Finset.card_empty] at h
  omega

/-- Counting occupied slots with a possible double slot. -/
theorem slot_count (S T X Y : Finset ι)
    (hT : T ⊆ S) (hX : X ⊆ S) (hY : Y ⊆ S)
    (hTX : Disjoint T X) (hTY : Disjoint T Y) :
    T.card + X.card + Y.card ≤ S.card + (X ∩ Y).card := by
  have hd : Disjoint T (X ∪ Y) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rcases Finset.mem_union.mp hj with hx | hy
    · exact Finset.disjoint_left.mp hTX hi hx
    · exact Finset.disjoint_left.mp hTY hi hy
  have hsub : T ∪ (X ∪ Y) ⊆ S := by
    intro i hi
    rcases Finset.mem_union.mp hi with ht | hxy
    · exact hT ht
    · rcases Finset.mem_union.mp hxy with hx | hy
      · exact hX hx
      · exact hY hy
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd] at h
  have hxy := Finset.card_union_add_card_inter X Y
  omega

/-- Rank cap of the fully bidirectional core. -/
theorem core_cap (S T X Y : Finset ι) (u v : ℕ)
    (hsum : u + v ≤ 1)
    (hT : T ⊆ S) (hX : X ⊆ S) (hY : Y ⊆ S)
    (hTX : Disjoint T X) (hTY : Disjoint T Y)
    (hux : 0 < u → X = ∅) (hvy : 0 < v → Y = ∅)
    (hcross : ∀ i ∈ X, ∀ j ∈ Y, i = j) :
    u + v + T.card + X.card + Y.card ≤ S.card + 1 := by
  have hd : (X ∩ Y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact hcross i (Finset.mem_inter.mp hi).1 j (Finset.mem_inter.mp hj).2
  have hbudget : u + v + (X ∩ Y).card ≤ 1 := by
    by_cases hz : u + v = 0
    · omega
    · have hpos : 0 < u ∨ 0 < v := by omega
      rcases hpos with hu | hv
      · simpa [hux hu] using hsum
      · simpa [hvy hv] using hsum
  have h := slot_count S T X Y hT hX hY hTX hTY
  omega

/-- Exact independent-set model of the six-vertex-per-slot graph.
allowCore is equality for the intact doubled fan; replacing it by
equality or (i=a ∧ j=b) deletes precisely the directed core arc a→b.
The outer arc predicate is the chosen tournament. -/
def Admissible (allowCore arc : ι → ι → Prop) (S : Finset ι)
    (u v : ℕ) (T X Y Z P Q : Finset ι) : Prop :=
  u + v ≤ 1 ∧
  T ⊆ S ∧ X ⊆ S ∧ Y ⊆ S ∧ Z ⊆ S ∧ P ⊆ S ∧ Q ⊆ S ∧
  Disjoint T X ∧ Disjoint T Y ∧ Disjoint T P ∧
  Disjoint Z P ∧ Disjoint Z Q ∧ Disjoint X Q ∧
  (0 < u → X = ∅) ∧ (0 < u → P = ∅) ∧ (0 < v → Y = ∅) ∧
  (∀ i ∈ X, ∀ j ∈ Y, allowCore i j) ∧
  (∀ i ∈ P, ∀ j ∈ Q, ¬ arc i j)

/-- Upper half of the exact ambient rank formula for every tournament
(in fact semicompleteness of the outer arc predicate suffices). -/
theorem ambient_upper (arc : ι → ι → Prop) (S T X Y Z P Q : Finset ι)
    (u v : ℕ)
    (hsemi : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → arc i j ∨ arc j i)
    (h : Admissible Eq arc S u v T X Y Z P Q) :
    u + v + T.card + X.card + Y.card + Z.card + P.card + Q.card ≤
      2 * S.card + 1 := by
  classical
  rcases h with ⟨hsum,hT,hX,hY,hZ,hP,hQ,hTX,hTY,hTP,hZP,hZQ,hXQ,
    hux,hup,hvy,hcross,houter⟩
  have hd : (P ∩ Q).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hne
    have hi' := Finset.mem_inter.mp hi
    have hj' := Finset.mem_inter.mp hj
    rcases hsemi i (hP hi'.1) j (hP hj'.1) hne with hij | hji
    · exact houter i hi'.1 j hj'.2 hij
    · exact houter j hj'.1 i hi'.2 hji
  have hslots := slot_count S Z P Q hZ hP hQ hZP hZQ
  have hcore := core_cap S T X Y u v hsum hT hX hY hTX hTY hux hvy hcross
  by_cases hz : (P ∩ Q).card = 0
  · omega
  · have hpos : 0 < (P ∩ Q).card := by omega
    obtain ⟨j,hj⟩ := Finset.card_pos.mp hpos
    have hjP := (Finset.mem_inter.mp hj).1
    have hjQ := (Finset.mem_inter.mp hj).2
    have hu : u = 0 := by
      by_contra hne
      have he := hup (by omega)
      rw [he] at hjP
      simpa using hjP
    have hjS := hP hjP
    have hcore' : u + v + T.card + X.card + Y.card ≤ S.card := by
      by_cases hjY : j ∈ Y
      · have hv : v = 0 := by
          by_contra hne
          have he := hvy (by omega)
          rw [he] at hjY
          simpa using hjY
        have hXe : X = ∅ := by
          ext i
          constructor
          · intro hi
            have hij := hcross i hi j hjY
            subst i
            exact False.elim (Finset.disjoint_left.mp hXQ hi hjQ)
          · intro hi
            exact False.elim (by simpa using hi)
        have hc := slot_count S T X Y hT hX hY hTX hTY
        simpa [hu,hv,hXe] using hc
      · have hT' : T ⊆ S.erase j := by
          intro i hi
          refine Finset.mem_erase.mpr ⟨?_, hT hi⟩
          intro hij
          subst i
          exact Finset.disjoint_left.mp hTP hi hjP
        have hX' : X ⊆ S.erase j := by
          intro i hi
          refine Finset.mem_erase.mpr ⟨?_, hX hi⟩
          intro hij
          subst i
          exact Finset.disjoint_left.mp hXQ hi hjQ
        have hY' : Y ⊆ S.erase j := by
          intro i hi
          refine Finset.mem_erase.mpr ⟨?_, hY hi⟩
          intro hij
          subst i
          exact hjY hi
        have hc := core_cap (S.erase j) T X Y u v hsum
          hT' hX' hY' hTX hTY hux hvy hcross
        rw [Finset.card_erase_of_mem hjS] at hc
        have hspos : 0 < S.card := Finset.card_pos.mpr ⟨j,hjS⟩
        omega
    omega

/-- Exact rank: an upper bound for all independent sets and a matching
explicit witness, uniformly over all slot sets and outer tournaments. -/
theorem ambient_exact (arc : ι → ι → Prop) (S : Finset ι)
    (hsemi : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → arc i j ∨ arc j i) :
    (∀ u v T X Y Z P Q, Admissible Eq arc S u v T X Y Z P Q →
      u + v + T.card + X.card + Y.card + Z.card + P.card + Q.card ≤
        2 * S.card + 1) ∧
    (∃ u v T X Y Z P Q, Admissible Eq arc S u v T X Y Z P Q ∧
      u + v + T.card + X.card + Y.card + Z.card + P.card + Q.card =
        2 * S.card + 1) := by
  constructor
  · intro u v T X Y Z P Q h
    exact ambient_upper arc S T X Y Z P Q u v hsemi h
  · refine ⟨1,0,S,∅,∅,S,∅,∅,?_,?_⟩
    · simp [Admissible]
    · simp <;> omega

/-- Every directed arc of the doubled core is critical in the ambient
rank model: deleting x_i y_j admits a set of size 2|S|+2.
The reverse direction remains present. -/
theorem core_arc_witness (arc : ι → ι → Prop) (S : Finset ι)
    (i j : ι) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (hloop : ¬ arc j j) :
    ∃ u v T X Y Z P Q,
      Admissible (fun a b => a = b ∨ (a = i ∧ b = j)) arc S u v T X Y Z P Q ∧
      u + v + T.card + X.card + Y.card + Z.card + P.card + Q.card =
        2 * S.card + 2 := by
  classical
  refine ⟨0,0,(S.erase i).erase j,{i},{i,j},S.erase j,{j},{j},?_,?_⟩
  · refine ⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      by simp,by simp,by simp,?_,?_⟩
    · intro a ha
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2
    · simpa using hi
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h | h
      · simpa [h] using hi
      · simpa [h] using hj
    · exact Finset.erase_subset
    · simpa using hj
    · simpa using hj
    · rw [Finset.disjoint_left]
      intro a ha hb
      have he := Finset.mem_singleton.mp hb
      subst a
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 rfl
    · rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with hb | hb
      · subst a
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 rfl
      · subst a
        exact (Finset.mem_erase.mp ha).1 rfl
    · rw [Finset.disjoint_left]
      intro a ha hb
      have he := Finset.mem_singleton.mp hb
      subst a
      exact (Finset.mem_erase.mp ha).1 rfl
    · rw [Finset.disjoint_left]
      intro a ha hb
      have he := Finset.mem_singleton.mp hb
      subst a
      exact (Finset.mem_erase.mp ha).1 rfl
    · rw [Finset.disjoint_left]
      intro a ha hb
      have he := Finset.mem_singleton.mp hb
      subst a
      exact (Finset.mem_erase.mp ha).1 rfl
    · rw [Finset.disjoint_left]
      intro a ha hb
      exact hij ((Finset.mem_singleton.mp ha).symm.trans
        (Finset.mem_singleton.mp hb))
    · intro a ha b hb
      simp only [Finset.mem_singleton] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      subst a
      rcases hb with hb | hb
      · exact Or.inl hb.symm
      · exact Or.inr ⟨rfl,hb⟩
    · intro a ha b hb
      simp only [Finset.mem_singleton] at ha hb
      subst a
      subst b
      exact hloop
  · have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm,hj⟩
    have h1 := Finset.card_erase_of_mem hi
    have h2 := Finset.card_erase_of_mem hj'
    have h3 := Finset.card_erase_of_mem hj
    have h4 : 0 < (S.erase i).card := Finset.card_pos.mpr ⟨j,hj'⟩
    have h5 : 0 < S.card := Finset.card_pos.mpr ⟨i,hi⟩
    have hp : ({i,j} : Finset ι).card = 2 := by simp [hij]
    simp only [Finset.card_singleton, hp, Nat.zero_add]
    omega

end Erdos165.TightGainUncrossing

#print axioms Erdos165.TightGainUncrossing.tight_overlap
#print axioms Erdos165.TightGainUncrossing.tight_uncrossing
#print axioms Erdos165.TightGainUncrossing.disjoint_tight_overlap
#print axioms Erdos165.TightGainUncrossing.slot_count
#print axioms Erdos165.TightGainUncrossing.core_cap
#print axioms Erdos165.TightGainUncrossing.ambient_upper
#print axioms Erdos165.TightGainUncrossing.ambient_exact
#print axioms Erdos165.TightGainUncrossing.core_arc_witness
