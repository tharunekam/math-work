import FleetHelpers.VertexLinks

/-! The minimum link-degree constraint used when extending a maximum one-vertex deletion. -/

namespace FleetHelpers.MaximumDeletion

open Finset FleetHelpers.VertexDeletion FleetHelpers.VertexLinks

def degree {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (x : V) : ℕ :=
  (H.filter fun e => x ∈ e).card

theorem card_link_eq_degree {n : ℕ} (v : Fin (n+1)) (H : Finset (Finset (Fin (n+1))))
    (hu : H.IsUniform 3) : (edgeLink v H).card = degree H v := by
  have a := card_decomposition v H hu
  rw [card_eraseVertex v H hu] at a
  have b := H.card_filter_add_card_filter_not (fun e => v ∈ e)
  unfold degree
  omega

theorem split_degree {n : ℕ} (v : Fin (n+1)) (i : Fin n) (H : Finset (Finset (Fin (n+1))))
    (hu : H.IsUniform 3) :
    degree (eraseVertex v H 3) i + degree (edgeLink v H) i = degree H (v.succAbove i) := by
  let w := v.succAbove i
  let K := H.filter fun e => w ∈ e
  have uniK : K.IsUniform 3 := fun e he => hu e (mem_filter.mp he).1
  have map_mem (e : Finset (Fin n)) : w ∈ e.map v.succAboveEmb ↔ i ∈ e := by
    change v.succAboveEmb i ∈ e.map v.succAboveEmb ↔ i ∈ e
    simp
  have absent : w ≠ v := Fin.succAbove_ne v i
  have delK : eraseVertex v K 3 = (eraseVertex v H 3).filter (fun e => i ∈ e) := by
    ext e
    simp only [eraseVertex,K,mem_filter,map_mem,and_assoc]
  have linkK : edgeLink v K = (edgeLink v H).filter (fun e => i ∈ e) := by
    ext e
    simp only [edgeLink,K,mem_filter,mem_insert,absent,false_or,map_mem,and_assoc]
  simpa only [delK,linkK,degree,K,w] using card_decomposition v K uniK

theorem minimum_link_degree {n : ℕ} (v : Fin (n+1)) (i : Fin n)
    (H : Finset (Finset (Fin (n+1)))) (hu : H.IsUniform 3)
    (largest : ∀ w, (eraseVertex w H 3).card ≤ (eraseVertex v H 3).card) :
    (edgeLink v H).card - degree (eraseVertex v H 3) i ≤ degree (edgeLink v H) i := by
  have hv := card_decomposition v H hu
  have hw := card_decomposition (v.succAbove i) H hu
  rw [card_link_eq_degree _ H hu] at hw
  have sum := split_degree v i H hu
  have bigger := largest (v.succAbove i)
  omega

end FleetHelpers.MaximumDeletion
