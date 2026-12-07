import CircleRankCuts
import CircleFourMeasurementCount

namespace Erdos132.CircleFourMeasurements
open Finset
open scoped Classical

private theorem bad_budget {α : Type*} (E : Finset α) (w : α→ℕ) (m Z : ℕ)
    (total : (∑e∈E,w e)*m≤2*Z*E.card) :
    8*Z*(E.filter (fun e => 8*Z<w e*m)).card≤2*Z*E.card := by
  classical
  let bad := E.filter (fun e => 8*Z<w e*m)
  calc
    _=∑_e∈bad,8*Z := by simp [bad,Nat.mul_comm]
    _≤∑e∈bad,w e*m := sum_le_sum (fun _ he => (mem_filter.mp he).2.le)
    _≤∑e∈E,w e*m := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by simp)
    _=(∑e∈E,w e)*m := (sum_mul _ _ _).symm
    _≤_ := total

/-- The short-step pigeonhole argument directly on a finite population.
The four ranks need not belong to the same palette. -/
theorem pack_ranks {α : Type*} (E : Finset α) (m s U V : ℕ) (mp : 0<m)
    (oldsize : m≤2*U) (newsize : m≤2*V) (size : E.card=m^2*s)
    (u u' : α→Fin U) (v v' : α→Fin V)
    (uto : (∑e∈E,jump (u e).val (u' e).val)*m≤2*U*E.card)
    (vto : (∑e∈E,jump (v e).val (v' e).val)*m≤2*V*E.card)
    (fibre : ∀T⊆E,∀i i' : Fin U,∀j j' : Fin V,
      (∀e∈T,u e=i ∧ u' e=i' ∧ v e=j ∧ v' e=j') → T.card≤8) :
    m^4*s≤5184*U^2*V^2 := by
  classical
  let du (e : α) := jump (u e).val (u' e).val
  let dv (e : α) := jump (v e).val (v' e).val
  let BU := E.filter (fun e => 8*U<du e*m)
  let BV := E.filter (fun e => 8*V<dv e*m)
  let T := E.filter (fun e => du e*m≤8*U ∧ dv e*m≤8*V)
  have costsU := bad_budget E du m U uto
  have costsV := bad_budget E dv m V vto
  have cover : E⊆T∪BU∪BV := by
    intro e he
    by_cases h : 8*U<du e*m
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,h⟩))
    by_cases k : 8*V<dv e*m
    · exact mem_union_right _ (mem_filter.mpr ⟨he,k⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,le_of_not_gt h,le_of_not_gt k⟩))
  have population : E.card≤T.card+BU.card+BV.card := calc
    _≤_ := card_le_card cover
    _≤(T∪BU).card+BV.card := card_union_le _ _
    _≤_ := Nat.add_le_add_right (card_union_le _ _) _
  have joint : m^2*s≤2*T.card := by
    rw [←size]
    exact joint_short E.card U V BU.card BV.card T.card (by omega) (by omega) costsU costsV population
  apply mixed_count m s U V T.card oldsize newsize joint
  let I := 8*U/m
  let J := 8*V/m
  let key (e : α) := (((u e).val,(v e).val),((u' e).val+I-(u e).val,(v' e).val+J-(v e).val))
  let box := (range U ×ˢ range V) ×ˢ (range (2*I+1) ×ˢ range (2*J+1))
  have decode (i j t : ℕ) (bound : jump i j≤t) : j+t-i+i=j+t ∧ j+t-i<2*t+1 := by
    unfold jump at bound
    rcases le_total i j with h|h
    · rw [min_eq_left h,max_eq_right h] at bound
      omega
    · rw [min_eq_right h,max_eq_left h] at bound
      omega
  have old (e : α) (he : e∈T) := decode (u e).val (u' e).val I
    ((Nat.le_div_iff_mul_le mp).mpr (mem_filter.mp he).2.1)
  have ext (e : α) (he : e∈T) := decode (v e).val (v' e).val J
    ((Nat.le_div_iff_mul_le mp).mpr (mem_filter.mp he).2.2)
  have maps (e : α) (he : e∈T) : key e∈box := by
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (u e).isLt,mem_range.mpr (v e).isLt⟩,
      mem_product.mpr ⟨mem_range.mpr (old e he).2,mem_range.mpr (ext e he).2⟩⟩
  have cap (a : (ℕ×ℕ)×(ℕ×ℕ)) (_ : a∈box) : (T.filter (fun e => key e=a)).card≤8 := by
    let F := T.filter (fun e => key e=a)
    change F.card≤8
    by_cases ne : F.Nonempty
    · obtain ⟨e,he⟩ := ne
      have sub : F⊆T := filter_subset _ _
      apply fibre F (sub.trans (filter_subset _ _)) (u e) (u' e) (v e) (v' e)
      intro f hf
      have eq : key f=key e := (mem_filter.mp hf).2.trans (mem_filter.mp he).2.symm
      have eu := congrArg (fun z : (ℕ×ℕ)×(ℕ×ℕ) => z.1.1) eq
      have ev := congrArg (fun z : (ℕ×ℕ)×(ℕ×ℕ) => z.1.2) eq
      have au := congrArg (fun z : (ℕ×ℕ)×(ℕ×ℕ) => z.2.1) eq
      have av := congrArg (fun z : (ℕ×ℕ)×(ℕ×ℕ) => z.2.2) eq
      dsimp only [key] at eu ev au av
      refine ⟨Fin.ext eu,Fin.ext ?_,Fin.ext ev,Fin.ext ?_⟩
      · have h₁ := (old f (sub hf)).1
        have h₂ := (old e (sub he)).1
        omega
      · have h₁ := (ext f (sub hf)).1
        have h₂ := (ext e (sub he)).1
        omega
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simp
  have count := card_le_mul_card_image_of_maps_to maps 8 cap
  simpa only [box,card_product,card_range,I,J,Nat.mul_assoc] using count

end Erdos132.CircleFourMeasurements
#print axioms Erdos132.CircleFourMeasurements.pack_ranks
