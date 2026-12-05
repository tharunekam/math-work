import FleetHelpers.ResidueCover
import FleetHelpers.ColourAveraging
import FleetHelpers.BlowupCount
import Mathlib.Data.ZMod.Defs

namespace FleetHelpers.ResidueCover

open Finset
open scoped Classical

theorem column {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [AddCommGroup C]
    (E : Finset V) {r : ℕ} (sz : E.card = r) :
    (Fintype.card C)^(r+1)*(univ.filter (fun x : (V → C) × C => Bad x.1 x.2 E)).card ≤
      ((Fintype.card C)^r+(Fintype.card C)^2*(Fintype.card C-1)^r)*Fintype.card ((V → C) × C) := by
  classical
  let q := Fintype.card C
  let N := Fintype.card (V → C)
  let M := univ.filter (fun χ : V → C => Omitted (fun i : E => χ i))
  let X := univ.filter (fun x : (V → C) × C => Bad x.1 x.2 E)
  let target := (univ : Finset (V → C)).image (fun χ => (χ,∑ i ∈ E, χ i))
  have sub : X ⊆ target ∪ M ×ˢ (univ : Finset C) := by
    intro x hx
    obtain ⟨χ,a⟩ := x
    rcases (mem_filter.mp hx).2 with sum | missed
    · exact mem_union_left _ (mem_image.mpr ⟨χ,mem_univ _,Prod.ext rfl sum⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,missed⟩,mem_univ _⟩)
  have total : X.card ≤ N + M.card*q := calc
    _ ≤ (target ∪ M ×ˢ (univ : Finset C)).card := card_le_card sub
    _ ≤ target.card+(M ×ˢ (univ : Finset C)).card := card_union_le _ _
    _ ≤ _ := by
      rw [card_product,card_univ]
      exact Nat.add_le_add_right (card_image_le.trans_eq card_univ) _
  let inc : (↥E) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have equality := FleetHelpers.RandomRestriction.restriction_count inc (fun f : E → C => Omitted f)
  have geom : q^r*M.card ≤ q*(q-1)^r*N := by
    calc
      _ = (univ.filter (fun f : E → C => Omitted f)).card*N := by
        simpa only [q,N,M,inc,Fintype.card_fun,Fintype.card_coe,sz] using equality
      _ ≤ _ := Nat.mul_le_mul_right N (by
        simpa only [q,Fintype.card_coe,sz] using local_omitted_count (↥E) C)
  change q^(r+1)*X.card ≤ (q^r+q^2*(q-1)^r)*Fintype.card ((V → C) × C)
  rw [Fintype.card_prod]
  change q^(r+1)*X.card ≤ (q^r+q^2*(q-1)^r)*(N*q)
  calc
    _ ≤ q^(r+1)*(N+M.card*q) := Nat.mul_le_mul_left _ total
    _ = q^r*(N*q)+q^2*(q^r*M.card) := by ring
    _ ≤ q^r*(N*q)+q^2*(q*(q-1)^r*N) := Nat.add_le_add_left (Nat.mul_le_mul_left _ geom) _
    _ = _ := by ring

/-- A finite, denominator-free estimate with any positive modulus and any
uniformity, on the exact extremal number for cliques of size at least r+1. -/
theorem finite (n r q k : ℕ) (hq : 0 < q) (hrk : r < k) :
    q^(r+1)*n.choose r ≤ q^(r+1)*Hypergraph.cliqueExtremalNumber n r k +
      (q^r+q^2*(q-1)^r)*n.choose r := by
  classical
  letI : NeZero q := ⟨hq.ne'⟩
  let C := ZMod q
  let T := (univ : Finset (Fin n)).powersetCard r
  let bad (x : (Fin n → C) × C) (e : Finset (Fin n)) := Bad x.1 x.2 e
  have rows (x : (Fin n → C) × C) :
      (T.filter fun e => ¬ bad x e).card ≤ Hypergraph.cliqueExtremalNumber n r k := by
    let H := T.filter fun e => ¬ bad x e
    have hu : H.IsUniform r := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
    have hf : ¬ H.ContainsCompleteHypergraph r k := by
      rintro ⟨S,sz,all⟩
      obtain ⟨U,subset,size⟩ := exists_subset_card_eq (s := S) (n := r+1) (by omega)
      obtain ⟨E,he,base⟩ := cover x.1 x.2 U size
      obtain ⟨eU,ec⟩ := mem_powersetCard.mp he
      exact (mem_filter.mp (all (mem_powersetCard.mpr ⟨eU.trans subset,ec⟩))).2 base
    exact FleetHelpers.Blowup.card_le_extremal_of_equiv (Equiv.refl _) H hu hf
  have h := FleetHelpers.ColourAveraging.packing_bound T bad (q^(r+1))
    (q^r+q^2*(q-1)^r) _ rows (fun e he => by
      simpa only [bad,C,ZMod.card] using column (C := C) e (mem_powersetCard.mp he).2)
  simpa only [T,card_powersetCard,card_univ,Fintype.card_fin] using h

#print axioms column
#print axioms finite
end FleetHelpers.ResidueCover
