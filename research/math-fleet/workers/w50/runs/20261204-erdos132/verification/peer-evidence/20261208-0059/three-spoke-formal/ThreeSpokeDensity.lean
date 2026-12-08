import ThreeSpokeSampling
import OMAStatements.S_erdos_132

namespace Erdos132.ThreeSpokeDensity
open Finset OMA.S_erdos_132

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem size_profiles : ∀ f : Fin 4→Fin 4,
    let n := ∑ i,(f i).val
    6*n < ∑ i,(f i).val*(n-(f i).val) →
    9≤n ∧ ∀i,0<(f i).val := by decide

theorem rich_ordered {α : Type*} (S : Finset α) (g : α→Fin 4) (E : Finset (α×α))
    (location : ∀e∈E,e.1∈S ∧ e.2∈S ∧ g e.1≠g e.2)
    (small : ∀k,(S.filter (fun x=>g x=k)).card≤3) (rich : 6*S.card<E.card) :
    9≤S.card ∧ ∀k,∃x∈S,g x=k := by
  classical
  let F (k : Fin 4) := S.filter (fun x=>g x=k)
  let H (k : Fin 4) := E.filter (fun p=>g p.1=k)
  have nc : S.card=∑ k,(F k).card := card_eq_sum_card_fiberwise (fun x _=>mem_univ (g x))
  have mc : E.card=∑ k,(H k).card := card_eq_sum_card_fiberwise (fun e _=>mem_univ (g e.1))
  have budget (k : Fin 4) : (H k).card ≤ (F k).card*(S.card-(F k).card) := by
    have inc : H k ⊆ F k ×ˢ (S \ F k) := by
      intro p h
      obtain ⟨hp,eq⟩ := mem_filter.mp h
      obtain ⟨x,y,ne⟩ := location p hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨x,eq⟩,mem_sdiff.mpr
        ⟨y,fun hy=>ne (eq.trans (mem_filter.mp hy).2.symm)⟩⟩
    have h := card_le_card inc
    rw [card_product,card_sdiff_of_subset (show F k⊆S from filter_subset _ _)] at h
    exact h
  let f (k : Fin 4) : Fin 4 := ⟨(F k).card,Nat.lt_succ_of_le (small k)⟩
  have den : 6*S.card<∑ k,(F k).card*(S.card-(F k).card) :=
    lt_of_lt_of_le (rich.trans_eq mc) (sum_le_sum (fun k _=>budget k))
  have tab := size_profiles f
  change (6*(∑ k,(F k).card)<∑ k,(F k).card*((∑ i,(F i).card)-(F k).card)) →
    9≤(∑ k,(F k).card) ∧ ∀k,0<(F k).card at tab
  rw [←nc] at tab
  obtain ⟨many,used⟩ := tab den
  refine ⟨many,fun k=>?_⟩
  obtain ⟨x,hx⟩ := card_pos.mp (used k)
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

theorem ordered_mass (S : Finset (EuclideanSpace ℝ (Fin 2))) (P : Finset ℝ) :
    2*(∑z∈P,pairMultiplicity S z)≤(S.offDiag.filter (fun e=>dist e.1 e.2∈P)).card := by
  classical
  let E := S.offDiag.filter (fun e=>dist e.1 e.2∈P)
  have twice (z : ℝ) (hz : z∈P) :
      2*pairMultiplicity S z≤(E.filter (fun e=>dist e.1 e.2=z)).card := by
    have eq : E.filter (fun e=>dist e.1 e.2=z)=S.offDiag.filter (fun e=>dist e.1 e.2=z) := by
      ext e
      simp only [E,mem_filter]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hz⟩,h.2⟩⟩
    rw [eq]
    unfold pairMultiplicity
    omega
  have mc : E.card=∑z∈P,(E.filter (fun e=>dist e.1 e.2=z)).card :=
    card_eq_sum_card_fiberwise (fun e he=>(mem_filter.mp he).2)
  calc
    2*(∑z∈P,pairMultiplicity S z) = ∑z∈P,2*pairMultiplicity S z := by rw [mul_sum]
    _ ≤ ∑z∈P,(E.filter (fun e=>dist e.1 e.2=z)).card := sum_le_sum (fun z hz=>twice z hz)
    _ = E.card := mc.symm

theorem rich_multiplicities (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (g : EuclideanSpace ℝ (Fin 2)→Fin 4) (P : Finset ℝ)
    (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (separates : ∀x∈S,∀y∈S,x≠y→dist x y∈P→g x≠g y)
    (rich : 3*S.card<∑z∈P,pairMultiplicity S z) :
    9≤S.card ∧ ∀k,∃x∈S,g x=k := by
  classical
  let E := S.offDiag.filter (fun e=>dist e.1 e.2∈P)
  have whereEdge : ∀e∈E,e.1∈S ∧ e.2∈S ∧ g e.1≠g e.2 := by
    intro e he
    obtain ⟨h,pal⟩ := mem_filter.mp he
    obtain ⟨x,y,ne⟩ := mem_offDiag.mp h
    exact ⟨x,y,separates _ x _ y ne pal⟩
  apply rich_ordered S g E whereEdge small
  exact lt_of_lt_of_le (by omega : 6*S.card<2*(∑z∈P,pairMultiplicity S z)) (ordered_mass S P)

#print axioms rich_ordered
#print axioms ordered_mass
#print axioms rich_multiplicities
end Erdos132.ThreeSpokeDensity
