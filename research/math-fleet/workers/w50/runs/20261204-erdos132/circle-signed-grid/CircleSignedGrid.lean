import Mathlib

namespace Erdos132.CircleSignedGrid
open Finset
open scoped Classical

abbrev EdgeCode := (ℕ×ℕ)×(ℕ×ℕ)

/-- Index every directed consecutive edge in every translated chain.
The code records its two starting ranks and two positive rank jumps.
Each eligible grid edge is allowed at most two preimages. -/
theorem translated_grid {α : Type*} (E : Finset α) (g translations M : ℕ)
    (number : E.card=g*translations) (grid : g≤M) (code : α→EdgeCode)
    (starts : ∀e∈E,(code e).1.1<M ∧ (code e).1.2<M)
    (steps : ∀e∈E,0<(code e).2.1 ∧ 0<(code e).2.2)
    (jumpMass : (∑e∈E,((code e).2.1+(code e).2.2))≤2*M*translations)
    (twice : ∀z : EdgeCode,(E.filter (fun e => code e=z)).card≤2) :
    g^3*translations≤100*M^4 := by
  classical
  by_cases empty : g=0
  · simp [empty]
  have gp : 0<g := by omega
  let H := 4*M/g+1
  have hp : 0<H := by dsimp [H]; omega
  have remainder := Nat.mod_lt (4*M) gp
  have division := Nat.mod_add_div (4*M) g
  have floorLe := Nat.div_mul_le_self (4*M) g
  rw [Nat.mul_comm (4*M/g) g] at floorLe
  have multiplication : g*H=g*(4*M/g)+g := by simp [H,Nat.mul_add]
  have low : 4*M≤g*H := by omega
  have high : g*H≤5*M := by omega
  let S := E.filter (fun e => (code e).2.1≤H ∧ (code e).2.2≤H)
  let L := E\S
  let box : Finset EdgeCode := (range M×ˢrange M)×ˢ(Icc 1 H×ˢIcc 1 H)
  have maps (e : α) (he : e∈S) : code e∈box := by
    obtain ⟨inside,hx,hy⟩ := mem_filter.mp he
    obtain ⟨sx,sy⟩ := starts e inside
    obtain ⟨px,py⟩ := steps e inside
    exact mem_product.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr sx,mem_range.mpr sy⟩,
       mem_product.mpr ⟨mem_Icc.mpr ⟨px,hx⟩,mem_Icc.mpr ⟨py,hy⟩⟩⟩
  have inside : S⊆E := filter_subset _ _
  have short : S.card≤2*M^2*H^2 := calc
    _=∑z∈box,(S.filter (fun e => code e=z)).card := card_eq_sum_card_fiberwise maps
    _≤∑_z∈box,2 := sum_le_sum (fun z _ =>
      (card_le_card (filter_subset_filter _ inside)).trans (twice z))
    _=_ := by simp [box,card_product,Nat.card_Icc] <;> ring
  have outside : L⊆E := sdiff_subset
  have long : L.card*H≤2*M*translations := calc
    _=∑_e∈L,H := by simp
    _≤∑e∈L,((code e).2.1+(code e).2.2) := by
      apply sum_le_sum
      intro e he
      obtain ⟨inside,large⟩ := mem_sdiff.mp he
      by_contra! tooSmall
      exact large (mem_filter.mpr ⟨inside,by omega,by omega⟩)
    _≤∑e∈E,((code e).2.1+(code e).2.2) :=
      sum_le_sum_of_subset_of_nonneg outside (fun _ _ _ => Nat.zero_le _)
    _≤_ := jumpMass
  have partition : L.card+S.card=E.card := by
    change (E\S).card+S.card=E.card
    rw [card_sdiff_of_subset inside,Nat.sub_add_cancel (card_le_card inside)]
  have atMostHalf : 2*L.card≤g*translations := by
    apply Nat.le_of_mul_le_mul_left (c:=H) _ hp
    have scaled := Nat.mul_le_mul_right translations low
    nlinarith only [long,scaled]
  have atLeastHalf : g*translations≤2*S.card := by omega
  have product : g*translations≤4*M^2*H^2 := by nlinarith only [short,atLeastHalf]
  calc
    g^3*translations=(g*translations)*g^2 := by ring
    _≤(4*M^2*H^2)*g^2 := Nat.mul_le_mul_right _ product
    _=4*M^2*(g*H)^2 := by ring
    _≤4*M^2*(5*M)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high 2)
    _=100*M^4 := by ring

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.translated_grid
