import W34HallMixed
import W34HallTransport

/-!
# The graph lift for a four-divisible cardinality
-/

namespace W34FourHallGraph

open W34GroupSigned W34GroupFourier W34HallFibers W34HallGraph
open W34HallMixed W34HallProduct W34HallTransport W34GraphMoments

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
  [DecidableEq G] [DecidableEq H]

theorem fiber_card_of_four_dvd {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A=Finset.univ) (h4 : 4 ∣ A.card)
    (π : G →+ H) (hπ : Function.Surjective π) (hd : Fintype.card H ∣ A.card) (b : H) :
    Fintype.card H * (A.filter (fun a => π a=b)).card=A.card := by
  classical
  apply fiber_card_of_vanishing
  intro χ hχ
  apply amplitude_vanish_of_divisor_of_four_dvd hB3 hS h4 (Fintype.card H) Fintype.card_pos hd
  · ext a
    simp only [AddChar.nsmul_apply,AddChar.compAddMonoidHom_apply,
      ← χ.map_nsmul_eq_pow,card_nsmul_eq_zero,χ.map_zero_eq_one,AddChar.zero_apply]
  · intro he
    apply hχ
    apply AddChar.compAddMonoidHom_injective_left π hπ
    exact he

theorem exists_graph_of_four_dvd {A : Finset (G × H)} (hB3 : IsB3 A)
    (hS : signedSupport A=Finset.univ) (h4 : 4 ∣ A.card)
    (hm : Fintype.card G=A.card) : ∃ f : G → H, A=labels f := by
  apply exists_graph_of_singleton_fibers
  intro b
  have h := fiber_card_of_four_dvd hB3 hS h4 (AddMonoidHom.fst G H)
    (fun z => ⟨(z,0),rfl⟩) (by rw [hm]) b
  trans (A.filter (fun p => (AddMonoidHom.fst G H) p = b)).card
  · apply congrArg Finset.card
    apply Finset.filter_congr
    intro p _
    rfl
  · apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := G))
    calc
      _ = A.card := h
      _ = _ := by rw [Nat.mul_one, hm]

theorem graph_form_of_four_dvd {A : Finset G} (hB3 : IsB3 A)
    (hS : signedSupport A=Finset.univ) {u v : ℕ}
    [Fintype (torsion G u)] [Fintype (torsion G v)]
    (hc : u.Coprime v) (hord : Fintype.card G=u*v) (h4 : 4 ∣ A.card) (hm : u=A.card) :
    ∃ f : torsion G u → torsion G v,
      A.image (equiv G hc hord) = labels f ∧
      IsB3 (labels f) ∧ signedSupport (labels f) = Finset.univ := by
  let e := equiv G hc hord
  have hA := isB3_image_equiv e hB3
  have hsup := support_image_equiv e hS
  have hsize : Fintype.card (torsion G u)=u := by
    simpa only [Nat.card_eq_fintype_card] using (factor_cards G hc hord).1
  have hcard : (A.image e).card=A.card := Finset.card_image_of_injective A e.injective
  obtain ⟨f,hf⟩ := exists_graph_of_four_dvd hA hsup (hcard.symm ▸ h4)
    (hsize.trans (hm.trans hcard.symm))
  exact ⟨f,hf,hf ▸ hA,hf ▸ hsup⟩

end W34FourHallGraph
