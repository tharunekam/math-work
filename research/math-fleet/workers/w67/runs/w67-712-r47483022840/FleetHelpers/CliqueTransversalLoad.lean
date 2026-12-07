import FleetHelpers.ApexReconstruction

namespace FleetHelpers.CliqueTransversalLoad
open Finset FleetHelpers.ApexTransversal
variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
noncomputable def cliques (F : Finset (Finset V)) (r k : Nat) :=
  ((univ : Finset V).powersetCard k).filter (fun Q => Q.powersetCard (r+1) ⊆ F)

theorem memCliques (F : Finset (Finset V)) (r k : Nat) (Q : Finset V) :
    Q ∈ cliques F r k ↔ Q.card=k ∧ Q.powersetCard (r+1) ⊆ F := by
  classical
  simp [cliques]

def through (K : Finset (Finset V)) (P : Finset V) := K.filter (fun Q => P ⊆ Q)

omit [Fintype V] in
theorem coverCount (K D : Finset (Finset V)) (hit : ∀ Q∈K, ∃ P∈D, P⊆Q) :
    K.card ≤ ∑ P∈D, (through K P).card := by
  classical
  have cover : K ⊆ D.biUnion (through K) := by
    intro Q h
    obtain ⟨P,hP,sub⟩ := hit Q h
    exact mem_biUnion.mpr ⟨P,hP,mem_filter.mpr ⟨h,sub⟩⟩
  exact (card_le_card cover).trans card_biUnion_le

theorem throughBound (K : Finset (Finset V)) (P : Finset V) (r k : Nat)
    (uniform : K.IsUniform k) (size : P.card=r) :
    (through K P).card ≤ ((Fintype.card V)-r).choose (k-r) := by
  classical
  let small := ((univ : Finset V) \ P).powersetCard (k-r)
  let sub := through K P
  have into : (sub.image (fun Q => Q \ P)) ⊆ small := by
    intro E h
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp h
    obtain ⟨member,inc⟩ := mem_filter.mp hQ
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left P (subset_univ _),by rw [card_sdiff_of_subset inc,uniform Q member,size]⟩
  have inject : Set.InjOn (fun Q : Finset V => Q \ P) (sub : Set (Finset V)) := by
    intro Q hQ T hT eqn
    change Q \ P = T \ P at eqn
    have h1 : P⊆Q := (mem_filter.mp hQ).2
    have h2 : P⊆T := (mem_filter.mp hT).2
    calc
      Q = (Q\P)∪P := (sdiff_union_of_subset h1).symm
      _ = (T\P)∪P := by rw [eqn]
      _ = T := sdiff_union_of_subset h2
  calc
    (through K P).card = (sub.image (fun Q => Q \ P)).card := (card_image_of_injOn inject).symm
    _ ≤ small.card := card_le_card into
    _ = _ := by simp [small,card_sdiff_of_subset (subset_univ P),size]

theorem capacity (F : Finset (Finset V)) (r k : Nat) (rk : r≤k) :
    (cliques F r k).card ≤ deficit F r k rk * ((Fintype.card V)-r).choose (k-r) := by
  classical
  obtain ⟨D,sub,size,hits⟩ := minBudget F r k rk
  have u : (cliques F r k).IsUniform k := fun Q h => ((memCliques F r k Q).mp h).1
  have cover : ∀ Q∈cliques F r k, ∃ P∈D, P⊆Q := by
    intro Q h
    obtain ⟨count,full⟩ := (memCliques F r k Q).mp h
    obtain ⟨P,hp,hd⟩ := hits Q count full
    exact ⟨P,hd,(mem_powersetCard.mp hp).1⟩
  calc
    _ ≤ ∑ P∈D, (through (cliques F r k) P).card := coverCount _ _ cover
    _ ≤ ∑ _P∈D, ((Fintype.card V)-r).choose (k-r) := by
      apply Finset.sum_le_sum
      intro P h
      exact throughBound _ P r k u (mem_powersetCard.mp (sub h)).2
    _ = _ := by simp [size]

end FleetHelpers.CliqueTransversalLoad
