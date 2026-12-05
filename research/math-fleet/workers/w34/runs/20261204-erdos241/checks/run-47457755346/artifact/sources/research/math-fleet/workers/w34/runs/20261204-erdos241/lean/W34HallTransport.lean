import W34HallGraph
import W34HallProduct

/-!
# Transport to the canonical graph over the first Hall factor
-/

namespace W34HallTransport

open W34GroupSigned W34GraphMoments W34HallGraph W34HallProduct

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

theorem multiset_sum_equiv (e : G ≃+ H) (m : Multiset G) :
    (m.map e).sum = e m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, map_add]

theorem isB3_image_equiv [DecidableEq H] (e : G ≃+ H) {A : Finset G} (hB3 : IsB3 A) :
    IsB3 (A.image e) := by
  intro m n hm hn hms hns he
  have supp (s : Multiset H) (hs : ∀ y ∈ s, y ∈ A.image e) :
      ∀ x ∈ s.map e.symm, x ∈ A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hs y hy)
    simpa only [e.symm_apply_apply] using ha
  apply Multiset.map_injective e.symm.injective
  exact hB3 _ _ (by simpa only [Multiset.card_map] using hm)
    (by simpa only [Multiset.card_map] using hn) (supp m hms) (supp n hns)
    (by rw [multiset_sum_equiv,multiset_sum_equiv,he])

theorem support_image_equiv [DecidableEq G] [DecidableEq H] [Fintype G] [Fintype H]
    (e : G ≃+ H) {A : Finset G} (hS : signedSupport A=Finset.univ) :
    signedSupport (A.image e) = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro z
  have hz : e.symm z ∈ signedSupport A := by rw [hS]; exact Finset.mem_univ _
  obtain ⟨⟨⟨a,b⟩,c⟩,habc,hv⟩ := Finset.mem_image.mp hz
  obtain ⟨hab,hc⟩ := Finset.mem_product.mp habc
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  apply Finset.mem_image.mpr
  refine ⟨((e a,e b),e c), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem e ha, Finset.mem_image_of_mem e hb⟩, Finset.mem_image_of_mem e hc⟩, ?_⟩
  change a+b-c=e.symm z at hv
  change e a+e b-e c=z
  rw [← map_add, ← map_sub, hv, e.apply_symm_apply]

theorem graph_form_of_coprime_order [Fintype G] [DecidableEq G] {A : Finset G}
    (hB3 : IsB3 A) (hS : signedSupport A=Finset.univ)
    {u v : ℕ} [Fintype (torsion G u)] [Fintype (torsion G v)]
    (hc : u.Coprime v) (hord : Fintype.card G=u*v)
    (hu : ¬ 2 ∣ u) (hm : u=A.card) :
    ∃ f : torsion G u → torsion G v,
      A.image (equiv G hc hord) = labels f ∧
      IsB3 (labels f) ∧ signedSupport (labels f) = Finset.univ := by
  let e := equiv G hc hord
  have hA := isB3_image_equiv e hB3
  have hsup := support_image_equiv e hS
  have hsize : Fintype.card (torsion G u)=u := by
    simpa only [Nat.card_eq_fintype_card] using (factor_cards G hc hord).1
  have hcard : (A.image e).card=A.card := Finset.card_image_of_injective A e.injective
  obtain ⟨f,hf⟩ := exists_graph_of_perfect hA hsup (hsize.symm ▸ hu)
    (hsize.trans (hm.trans hcard.symm))
  exact ⟨f,hf,hf ▸ hA,hf ▸ hsup⟩

end W34HallTransport
