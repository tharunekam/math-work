import Mathlib

namespace Erdos132.CappedMatchings
open Finset
open scoped Classical

noncomputable def vertices {α : Type*} [DecidableEq α] (p : α×α) : Finset α := {p.1,p.2}

def separated {α : Type*} [DecidableEq α] (S : Finset (α×α)) : Prop :=
  (↑S : Set (α×α)).Pairwise (fun e f=>Disjoint (vertices e) (vertices f))

/-- If every pair of colours has a large common vertex cover, a single
vertex-disjoint collection saturates all but at most one palette entry. -/
theorem capped_matching {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (P : Finset β) (colour : α×α→β) (m N C : ℕ)
    (cost : ∀W⊆A,∀d∈P,∀e∈P,d≠e→
      (∀p∈A.offDiag,(colour p=d ∨ colour p=e)→p.1∈W ∨ p.2∈W)→N≤C*W.card)
    (small : C*(2*(m*P.card))<N) :
    ∃S⊆A.offDiag, separated S ∧ (∀p∈S,colour p∈P) ∧
      (∀d∈P,(S.filter (fun p=>colour p=d)).card≤m) ∧
      (P.filter (fun d=>(S.filter (fun p=>colour p=d)).card<m)).card≤1 := by
  classical
  let valid (S : Finset (α×α)) := separated S ∧ (∀p∈S,colour p∈P) ∧
      (∀d∈P,(S.filter (fun p=>colour p=d)).card≤m)
  let candidates := A.offDiag.powerset.filter valid
  have init : (∅ : Finset (α×α))∈candidates := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (empty_subset _),?_⟩
    simp [valid,separated]
  obtain ⟨S,hs,maximal⟩ := exists_max_image candidates Finset.card ⟨_,init⟩
  obtain ⟨sub,admissible⟩ := mem_filter.mp hs
  have subA := mem_powerset.mp sub
  obtain ⟨sep,into,limited⟩ := admissible
  let W := S.biUnion vertices
  have wA : W⊆A := by
    intro x hx
    obtain ⟨p,ps,ends⟩ := mem_biUnion.mp hx
    obtain ⟨a,b,_⟩ := mem_offDiag.mp (subA ps)
    rcases mem_insert.mp ends with eq|h
    · simpa [eq] using a
    · simpa [mem_singleton.mp h] using b
  have ec : S.card≤m*P.card := card_le_mul_card_image_of_maps_to into m limited
  have wc : W.card≤2*(m*P.card) := by
    calc
      W.card≤∑p∈S,(vertices p).card := card_biUnion_le
      _≤∑_p∈S,2 := sum_le_sum (fun p _=>card_le_two)
      _=2*S.card := by simp [Nat.mul_comm]
      _≤_ := Nat.mul_le_mul_left _ ec
  have covers (d : β) (hd : d∈P) (nonfull : (S.filter (fun p=>colour p=d)).card<m)
      (p : α×α) (hp : p∈A.offDiag) (col : colour p=d) : p.1∈W ∨ p.2∈W := by
    by_contra nen
    push_neg at nen
    obtain ⟨n₁,n₂⟩ := nen
    have dis (q : α×α) (hq : q∈S) : Disjoint (vertices p) (vertices q) := by
      apply disjoint_left.mpr
      intro x px qx
      have xw : x∈W := mem_biUnion.mpr ⟨q,hq,qx⟩
      rcases mem_insert.mp px with eq|eq
      · exact n₁ (eq ▸ xw)
      · exact n₂ ((mem_singleton.mp eq) ▸ xw)
    have fresh : p∉S := fun pr=>n₁ (mem_biUnion.mpr ⟨p,pr,mem_insert_self _ _⟩)
    have bigger : insert p S∈candidates := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hp subA),?_,?_,?_⟩
      · intro i hi j hj diff
        rcases mem_insert.mp hi with rfl|iS
        · rcases mem_insert.mp hj with rfl|jS
          · exact False.elim (diff rfl)
          · exact dis j jS
        · rcases mem_insert.mp hj with rfl|jS
          · exact (dis i iS).symm
          · exact sep iS jS diff
      · intro q hq
        rcases mem_insert.mp hq with rfl|pr
        · simpa [col] using hd
        · exact into q pr
      · intro r hr
        by_cases same : colour p=r
        · have rd : r=d := same.symm.trans col
          subst r
          rw [Finset.filter_insert]
          simp only [col,if_pos rfl]
          have c := card_insert_le p (S.filter fun q=>colour q=d)
          omega
        · simpa [Finset.filter_insert,same] using limited r hr
    have no := maximal (insert p S) bigger
    rw [card_insert_of_notMem fresh] at no
    omega
  refine ⟨S,subA,sep,into,limited,Finset.card_le_one.mpr ?_⟩
  intro d hd e he
  by_contra diff
  obtain ⟨dp,dSmall⟩ := mem_filter.mp hd
  obtain ⟨ep,eSmall⟩ := mem_filter.mp he
  have bound := cost W wA d dp e ep diff (by
    intro p hp h
    exact h.elim (covers d dp dSmall p hp) (covers e ep eSmall p hp))
  exact (not_lt_of_ge (bound.trans (Nat.mul_le_mul_left C wc))) small

end Erdos132.CappedMatchings
#print axioms Erdos132.CappedMatchings.capped_matching
