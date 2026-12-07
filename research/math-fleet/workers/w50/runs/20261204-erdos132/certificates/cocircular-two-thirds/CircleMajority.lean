import Mathlib

namespace Erdos132.CircleMajority

open Finset
open scoped Pointwise

variable {G : Type*} [CommGroup G] [DecidableEq G]

def partners (B : Finset G) (g : G) : Finset G := B.filter (fun z => g*z ∈ B)

private theorem inj_quotient (u : G) : Function.Injective (fun z : G => u/z) := by
  intro a b e
  simpa [div_eq_mul_inv] using e

private theorem undo_quotient (u x : G) : u/(u/x)=x := by
  simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

/-- Every angular quotient with a witness is realized by enough ordered pairs.
The counting is valid for quotients of any finite subset of an abelian group. -/
theorem quotient_representations (B : Finset G) {u v : G} (hu : u ∈ B) (hv : v ∈ B) :
    2*B.card ≤ (B/B).card + (partners B (u/v)).card := by
  classical
  let U := B.image (fun z => u/z)
  let V := B.image (fun z => v/z)
  have subset (a : G) (ha : a ∈ B) : B.image (fun z => a/z) ⊆ B/B := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_div.mpr ⟨a,ha,z,hz,rfl⟩
  have htotal : (U ∪ V).card ≤ (B/B).card :=
    Finset.card_le_card (Finset.union_subset (subset u hu) (subset v hv))
  have common : (U ∩ V).image (fun z => v/z) ⊆ partners B (u/v) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hU,hV⟩ := Finset.mem_inter.mp hz
    obtain ⟨s,hs,es⟩ := Finset.mem_image.mp hU
    obtain ⟨t,ht,et⟩ := Finset.mem_image.mp hV
    have ev : v/z=t := by rw [← et, undo_quotient]
    have eu : u/z=s := by rw [← es, undo_quotient]
    have prod : (u/v)*(v/z)=u/z := by simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    exact Finset.mem_filter.mpr ⟨ev.symm ▸ ht, (prod.trans eu).symm ▸ hs⟩
  have hcommon := Finset.card_le_card common
  rw [Finset.card_image_of_injective _ (inj_quotient v)] at hcommon
  have hcard := Finset.card_union_add_card_inter U V
  have hU : U.card=B.card := Finset.card_image_of_injective _ (inj_quotient u)
  have hV : V.card=B.card := Finset.card_image_of_injective _ (inj_quotient v)
  omega

theorem inverse_mem_quotients (B : Finset G) {g : G} (hg : g ∈ B/B) :
    g⁻¹ ∈ B/B := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_div.mp hg
  exact Finset.mem_div.mpr ⟨v,hv,u,hu,by simp⟩

/-- Below the three-halves threshold the quotient set is closed under products. -/
theorem mul_mem_quotients (B : Finset G) (small : 2*(B/B).card < 3*B.card)
    {g h : G} (hg : g ∈ B/B) (hh : h ∈ B/B) : g*h ∈ B/B := by
  classical
  have rich {a : G} (ha : a ∈ B/B) : B.card < 2*(partners B a).card := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_div.mp ha
    have rep := quotient_representations B hu hv
    omega
  let P := partners B g
  let Q := partners B h⁻¹
  have hp : B.card < 2*P.card := rich hg
  have hq : B.card < 2*Q.card := rich (inverse_mem_quotients B hh)
  have hu : (P ∪ Q).card ≤ B.card := by
    apply Finset.card_le_card
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard := Finset.card_union_add_card_inter P Q
  have hz : 0 < (P ∩ Q).card := by omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hz
  obtain ⟨hP,hQ⟩ := Finset.mem_inter.mp hz
  have hx : g*z ∈ B := (Finset.mem_filter.mp hP).2
  have hy : h⁻¹*z ∈ B := (Finset.mem_filter.mp hQ).2
  exact Finset.mem_div.mpr ⟨g*z,hx,h⁻¹*z,hy,by
    simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]⟩

def quotientSubgroup (B : Finset G) (hb : B.Nonempty)
    (small : 2*(B/B).card < 3*B.card) : Subgroup G where
  carrier := ↑(B/B)
  one_mem' := by
    obtain ⟨u,hu⟩ := hb
    exact Finset.mem_div.mpr ⟨u,hu,u,hu,by simp⟩
  mul_mem' := mul_mem_quotients B small
  inv_mem' := inverse_mem_quotients B

/-- With 2m sites and m realized lengths, all but one frequent length leave
exactly one available unordered edge. -/
theorem even_budget_singleton (m rareMass : ℕ) (hm : 1 ≤ m)
    (budget : (m-1)*(2*m+1) + rareMass ≤ m*(2*m-1)) : rareMass ≤ 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  have ha : (j+1)-1=j := by omega
  have hb : 2*(j+1)-1=2*j+1 := by omega
  rw [ha,hb] at budget
  nlinarith

/-- The elementary six-arc estimate need only be checked up to order 399. -/
theorem order_le_399 (t hits : ℕ) (dense : t/2 ≤ hits) (arcs : hits ≤ 66+t/3) :
    t ≤ 399 := by omega

#print axioms quotient_representations
#print axioms mul_mem_quotients
#print axioms quotientSubgroup
#print axioms even_budget_singleton
#print axioms order_le_399

end Erdos132.CircleMajority
