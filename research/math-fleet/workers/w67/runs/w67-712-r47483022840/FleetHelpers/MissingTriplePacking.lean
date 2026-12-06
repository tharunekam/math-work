import FleetHelpers.ColourExtensionWords
import FleetHelpers.RepeatedWords
import FleetHelpers.Codegree

/-! Disjoint missing triples provide a linear supply of repeated colour pairs. -/

namespace FleetHelpers.MissingTriplePacking

open Finset

variable {V : Type*} [DecidableEq V]

/-- Opposite pairs and two arrows from the same vertex into an ordinary edge are forbidden. -/
structure Admissible (H : Finset (Finset V)) (A : Finset (V × V)) : Prop where
  noOpp : ∀ i j, (i,j) ∈ A → (j,i) ∉ A
  noFork : ∀ i j k, (i,j) ∈ A → (i,k) ∈ A → j ≠ k → ({i,j,k} : Finset V) ∉ H

private theorem missing (H : Finset (Finset V)) (hf : ¬H.ContainsCompleteHypergraph 3 4)
    (S : Finset V) (size : 4 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ({a,b,c} : Finset V) ∉ H := by
  classical
  obtain ⟨T,sub,four⟩ := Finset.exists_subset_card_eq size
  obtain ⟨e,he,hole⟩ : ∃ e ∈ T.powersetCard 3, e ∉ H := by
    by_contra! h
    exact hf ⟨T,four,fun e he => h e he⟩
  obtain ⟨et,ec⟩ := mem_powersetCard.mp he
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp ec
  exact ⟨a,sub (et (by simp)),b,sub (et (by simp)),c,sub (et (by simp)),ab,ac,bc,hole⟩

private def block (a b c p : V) : Finset (V × V) := {(a,b),(a,c),(b,c),(c,p)}

private theorem block_mem {a b c p i j : V} :
    (i,j) ∈ block a b c p ↔ (i=a ∧ j=b) ∨ (i=a ∧ j=c) ∨
      (i=b ∧ j=c) ∨ (i=c ∧ j=p) := by
  simp only [block,mem_insert,mem_singleton,Prod.mk.injEq]

/-- Three fresh vertices make four new arrows. The old arrows may also target the new source. -/
private theorem extend {H : Finset (Finset V)} {D : Finset V} {A : Finset (V × V)}
    {a b c p : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ad : a ∉ D) (bd : b ∉ D) (cd : c ∉ D) (pd : p ∈ D)
    (hole : ({a,b,c} : Finset V) ∉ H) (old : Admissible H A)
    (src : ∀ i j, (i,j) ∈ A → i ∈ D ∧ (j = a ∨ j ∈ D)) :
    Admissible H (A ∪ block a b c p) ∧
      (A ∪ block a b c p).card = A.card + 4 := by
  classical
  have ap : a ≠ p := by rintro rfl; exact ad pd
  have bp : b ≠ p := by rintro rfl; exact bd pd
  have cp : c ≠ p := by rintro rfl; exact cd pd
  have reverse : ({a,c,b} : Finset V) = {a,b,c} := by rw [pair_comm c b]
  constructor
  · constructor
    · intro i j ij ji
      rcases mem_union.mp ij with u | u <;> rcases mem_union.mp ji with v | v
      · exact old.noOpp i j u v
      · have supp := src _ _ u
        have pair := block_mem.mp v
        grind
      · have supp := src _ _ v
        have pair := block_mem.mp u
        grind
      · have first := block_mem.mp u
        have second := block_mem.mp v
        grind
    · intro i j k ij ik jk he
      rcases mem_union.mp ij with u | u <;> rcases mem_union.mp ik with v | v
      · exact old.noFork i j k u v jk he
      · have supp := src _ _ u
        have pair := block_mem.mp v
        grind
      · have supp := src _ _ v
        have pair := block_mem.mp u
        grind
      · have first := block_mem.mp u
        have second := block_mem.mp v
        grind
  · have dis : Disjoint A (block a b c p) := by
      apply disjoint_left.mpr
      rintro ⟨i,j⟩ hA hB
      have supp := src _ _ hA
      have pair := block_mem.mp hB
      grind
    rw [card_union_of_disjoint dis]
    simp [block,ab,ac,bc,ap,bp,cp]

/-- A tetrahedron-free family always has at least m+floor((m-1)/3) admissible ordered pairs
on any m of its vertices, for m≥4. -/
theorem packing (H : Finset (Finset V)) (hf : ¬H.ContainsCompleteHypergraph 3 4)
    (S : Finset V) (hs : 4 ≤ S.card) :
    ∃ A : Finset (V × V), A ⊆ S ×ˢ S ∧ Admissible H A ∧
      S.card + (S.card-1)/3 ≤ A.card := by
  classical
  suffices aux : ∀ n (T : Finset V), T.card = n → 4 ≤ n →
      ∃ A : Finset (V × V), A ⊆ T ×ˢ T ∧ Admissible H A ∧ n+(n-1)/3 ≤ A.card by
    exact aux _ S rfl hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T tn large
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc,hole⟩ := missing H hf T (by omega)
    let D := ((T.erase a).erase b).erase c
    have hD (v : V) : v ∈ D ↔ v ≠ c ∧ v ≠ b ∧ v ≠ a ∧ v ∈ T := by simp only [D,mem_erase]
    have ad : a ∉ D := by simp [hD]
    have bd : b ∉ D := by simp [hD]
    have cd : c ∉ D := by simp [hD]
    have sub : D ⊆ T := fun i hi => ((hD i).mp hi).2.2.2
    have hc' : c ∈ (T.erase a).erase b := by simp [hc,Ne.symm ac,Ne.symm bc]
    have hb' : b ∈ T.erase a := by simp [hb,Ne.symm ab]
    have size : D.card = n-3 := by
      simp only [D,card_erase_of_mem hc',card_erase_of_mem hb',card_erase_of_mem ha,tn] <;> omega
    obtain ⟨p,pd⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    obtain ⟨A,source,adm,howmany⟩ : ∃ A : Finset (V × V),
        (∀ i j, (i,j) ∈ A → i ∈ D ∧ (j=a ∨ j∈D)) ∧
        Admissible H A ∧ n+(n-1)/3 ≤ A.card+4 := by
      by_cases rec : 4 ≤ D.card
      · obtain ⟨A,inc,valid,count⟩ := ih D.card (by omega) D rfl rec
        refine ⟨A,?_,valid,by omega⟩
        intro i j h
        obtain ⟨hi,hj⟩ := mem_product.mp (inc h)
        exact ⟨hi,Or.inr hj⟩
      · let g : V ↪ (V × V) := ⟨fun i => (i,a),fun _ _ e => congrArg Prod.fst e⟩
        let A := D.map g
        have edge (i j : V) (h : (i,j) ∈ A) : i ∈ D ∧ j = a := by
          obtain ⟨v,vd,e⟩ := mem_map.mp h
          change (v,a) = (i,j) at e
          cases e
          exact ⟨vd,rfl⟩
        have valid : Admissible H A := by
          constructor
          · intro i j u v
            have one := edge _ _ u
            have two := edge _ _ v
            grind
          · intro i j k u v jk
            have one := edge _ _ u
            have two := edge _ _ v
            grind
        refine ⟨A,fun i j h => ⟨(edge i j h).1,Or.inl (edge i j h).2⟩,valid,?_⟩
        simp only [A,card_map]
        omega
    obtain ⟨valid,count⟩ := extend ab ac bc ad bd cd pd hole adm source
    refine ⟨A ∪ block a b c p,?_,valid,by omega⟩
    rintro ⟨i,j⟩ he
    apply mem_product.mpr
    rcases mem_union.mp he with h | h
    · obtain ⟨hi,rfl | hj⟩ := source _ _ h
      · exact ⟨sub hi,ha⟩
      · exact ⟨sub hi,sub hj⟩
    · have pair := block_mem.mp h
      have hp := sub pd
      grind

end FleetHelpers.MissingTriplePacking
