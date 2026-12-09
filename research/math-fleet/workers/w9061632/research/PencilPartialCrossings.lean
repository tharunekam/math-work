import SixSupport12Hub

namespace E19Twelve
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- Count each outside block's actual overlap with a fixed old point set. -/
theorem outside_union_weighted (U : Finset V) (Q : Finset (Finset V)) :
    (U ∪ Q.biUnion id).card + (∑ b ∈ Q, (U ∩ b).card) ≤
      U.card + ∑ b ∈ Q, b.card := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert b Q fresh ih =>
    have sub : U ∩ b ⊆ (U ∪ Q.biUnion id) ∩ b := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1,
        (Finset.mem_inter.mp hx).2⟩
    have bound := Finset.card_le_card sub
    have cap := Finset.card_union_add_card_inter (U ∪ Q.biUnion id) b
    have same : U ∪ (insert b Q).biUnion id = (U ∪ Q.biUnion id) ∪ b := by
      simp only [Finset.biUnion_insert, id_eq, Finset.union_assoc, Finset.union_left_comm,
        Finset.union_comm]
    rw [same,Finset.sum_insert fresh,Finset.sum_insert fresh]
    omega

/-- Each pencil line that an outside block meets contributes a different
occupied point. No intersection assumption is made on the remaining lines. -/
theorem partial_crossing (P : Finset (Finset V)) (b : Finset V) (hub : V)
    (pencil : ∀ a ∈ P, hub ∈ a) (out : hub ∉ b)
    (linear : ∀ a ∈ P, ∀ c ∈ P, a ≠ c → (a ∩ c).card ≤ 1) :
    (P.filter (fun a => (b ∩ a).Nonempty)).card ≤ (P.biUnion id ∩ b).card := by
  classical
  let T := P.filter (fun a => (b ∩ a).Nonempty)
  have sub : T ⊆ P := Finset.filter_subset _ _
  have count := E19Pencil.pencil_crossing T b hub (fun a ha => pencil a (sub ha)) out
    (fun a ha c hc ne => linear a (sub ha) c (sub hc) ne)
    (fun a ha => (Finset.mem_filter.mp ha).2)
  have projection : b ∩ T.biUnion id ⊆ P.biUnion id ∩ b := by
    intro x hx
    obtain ⟨xb,xt⟩ := Finset.mem_inter.mp hx
    obtain ⟨a,ha,xa⟩ := Finset.mem_biUnion.mp xt
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨a,sub ha,xa⟩,xb⟩
  exact count.trans (Finset.card_le_card projection)

/-- Incidence excess dominates all observed pencil/outside crossings, plus
the repetitions at the hub itself. -/
theorem partial_pencil_budget (P Q : Finset (Finset V)) (hub : V)
    (pencil : ∀ a ∈ P, hub ∈ a) (outside : ∀ b ∈ Q, hub ∉ b)
    (linear : ∀ a ∈ P, ∀ c ∈ P, a ≠ c → (a ∩ c).card ≤ 1) :
    (P.biUnion id ∪ Q.biUnion id).card + P.card +
      (∑ b ∈ Q, (P.filter (fun a => (b ∩ a).Nonempty)).card) ≤
      (∑ a ∈ P, a.card) + (∑ b ∈ Q, b.card) + 1 := by
  classical
  have head := E19Pencil.pencil_union P hub pencil
  have tail := outside_union_weighted (P.biUnion id) Q
  have hits := Finset.sum_le_sum (s := Q) (fun b hb => partial_crossing P b hub pencil (outside b hb) linear)
  omega

#print axioms outside_union_weighted
#print axioms partial_crossing
#print axioms partial_pencil_budget
end E19Twelve
