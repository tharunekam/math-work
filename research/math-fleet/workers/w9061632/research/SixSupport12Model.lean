module
public import SixSupport12Hub
public import SixSupport12Tips
public import SixPencilRelabel
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Finset.BooleanAlgebra

@[expose] public section

namespace E19Twelve
open Finset
open scoped BigOperators

/-- Any six pairwise meeting large lines of the registered support-twelve
problem are precisely the six frozen masks, after a permutation of the points. -/
theorem six_to_masks (S : Finset (Finset (Fin 13))) (six : S.card = 6)
    (linear : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1)
    (clique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).Nonempty)
    (sizes : ∀ a ∈ S, 3 ≤ a.card ∧ a.card ≤ 5) (support : (S.biUnion id).card = 12)
    (incidence : (∑ b ∈ S, b.card) ≤ 21) :
    ∃ row : Fin 6 → Finset (Fin 13), ∃ e : Fin 13 ≃ Fin 13,
      S = Finset.univ.image row ∧ ∀ r u,
        decide (e u ∈ row r) = (standardPencilMask r).testBit u.val := by
  classical
  obtain ⟨v,b,hb,q,hq,five,off,hub,bsize,covered,quad,triples⟩ :=
    six_line_sizes S six linear clique sizes support incidence
  let P := S.erase b
  have lin : ∀ a ∈ P, ∀ c ∈ P, a ≠ c → (a ∩ c).card ≤ 1 := fun a ha c hc =>
    linear a (Finset.mem_of_mem_erase ha) c (Finset.mem_of_mem_erase hc)
  have one (a) (ha : a ∈ P) : (a ∩ b).card = 1 := by
    have low := Finset.card_pos.mpr (clique a (Finset.mem_of_mem_erase ha) b hb (Finset.ne_of_mem_erase ha))
    have high := linear a (Finset.mem_of_mem_erase ha) b hb (Finset.ne_of_mem_erase ha)
    omega
  obtain ⟨cross,hit,cardTips,_,_⟩ := transversal_coordinates P b v hub off covered lin one
  let base : Fin 5 ≃ P := (Fintype.equivFinOfCardEq
    (by simpa only [Fintype.card_coe] using five : Fintype.card P = 5)).symm
  let ix : Fin 5 := base.symm ⟨q,hq⟩
  let order : Fin 5 ≃ P := (Equiv.swap 0 ix).trans base
  have first : (order 0).val = q := by
    simp [order,ix]
  let L (j : Fin 5) := (order j).val
  let h := order.trans cross
  have sz (j : Fin 5) : (((L j).erase v).erase (h j).val).card = if j = 0 then 2 else 1 := by
    have count := cardTips (order j)
    by_cases zero : j = 0
    · subst j
      have size0 : (order 0).val.card = 4 := by simpa only [first] using quad
      change (((order 0).val.erase v).erase (cross (order 0)).val).card = _
      simp only [if_pos rfl]
      omega
    · have different : L j ≠ q := by
        intro eq
        exact zero (order.injective (Subtype.ext (eq.trans first.symm)))
      have t := triples (L j) (Finset.mem_erase.mpr ⟨different,(order j).property⟩)
      change (((order j).val.erase v).erase (cross (order j)).val).card = _
      simp only [if_neg zero]
      change (order j).val.card = 3 at t
      omega
  have dj (j k : Fin 5) (ne : j ≠ k) : Disjoint ((L j).erase v) ((L k).erase v) := by
    apply Finset.disjoint_left.mpr
    intro x xj xk
    obtain ⟨notV,a⟩ := Finset.mem_erase.mp xj
    have distinct : L j ≠ L k := fun eq => ne (order.injective (Subtype.ext eq))
    have cap := lin (L j) (order j).property (L k) (order k).property distinct
    exact notV (Finset.card_le_one.mp cap x (Finset.mem_inter.mpr ⟨a,Finset.mem_of_mem_erase xk⟩)
      v (Finset.mem_inter.mpr ⟨hub _ (order j).property,hub _ (order k).property⟩))
  have missing : (S.biUnion id)ᶜ.Nonempty := Finset.card_pos.mp (by simp [Finset.card_compl,support])
  obtain ⟨hole,hole_mem⟩ := missing
  have away (a) (ha : a ∈ S) : hole ∉ a := fun hx =>
    Finset.mem_compl.mp hole_mem (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)
  obtain ⟨e,layout⟩ := relabel_six_pencil b L v hole h off (away b hb)
    (fun j => hub _ (order j).property) (fun j => away _ (Finset.mem_of_mem_erase (order j).property))
    (fun j => hit (order j)) sz dj
  let row (r : Fin 6) := if r.val = 0 then b else L ⟨r.val - 1, by omega⟩
  refine ⟨row,e,?_,layout⟩
  ext a
  constructor
  · intro ha
    by_cases eq : a = b
    · exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,by simpa [row] using eq.symm⟩
    · obtain ⟨j,chosen⟩ := order.surjective (⟨a,Finset.mem_erase.mpr ⟨eq,ha⟩⟩ : P)
      refine Finset.mem_image.mpr ⟨j.succ,Finset.mem_univ _,?_⟩
      have chosenLine : L j = a := congrArg Subtype.val chosen
      simpa [row,Fin.succ] using chosenLine
  · intro ha
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ha
    by_cases z : r.val = 0
    · simpa [row,z] using hb
    · simp only [row,if_neg z]
      exact Finset.mem_of_mem_erase (order _).property

#print axioms six_to_masks
end E19Twelve
