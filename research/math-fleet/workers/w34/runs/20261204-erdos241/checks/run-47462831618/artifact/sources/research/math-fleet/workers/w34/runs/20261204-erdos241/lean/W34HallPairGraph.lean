import W34HallTransport
import W34TwoLabelConstraint

/-! # Recovering two actual graph sections over an odd Hall factor -/

namespace W34HallPairGraph

open W34GroupSigned W34HallFibers W34HallProduct W34HallTransport
open W34TwoLabelConstraint W34HallInduction

variable {B C : Type*} [AddCommGroup B] [AddCommGroup C] [Fintype B]
  [DecidableEq B] [DecidableEq C]

omit [AddCommGroup B] [AddCommGroup C] [Fintype B] in
theorem exists_pair_over_fst (A : Finset (B × C)) (b : B)
    (h : (A.filter (fun p => p.1=b)).card=2) :
    ∃ x y : C, x≠y ∧ ∀ c, (b,c)∈A ↔ c=x ∨ c=y := by
  obtain ⟨⟨i,x⟩,⟨j,y⟩,hxy,he⟩ := Finset.card_eq_two.mp h
  have hi : (i,x) ∈ A.filter (fun p => p.1=b) := by rw [he]; exact Finset.mem_insert_self _ _
  have hj : (j,y) ∈ A.filter (fun p => p.1=b) := by rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hif : i=b := (Finset.mem_filter.mp hi).2
  have hjf : j=b := (Finset.mem_filter.mp hj).2
  subst i
  subst j
  refine ⟨x,y,fun hh => hxy (Prod.ext rfl hh),?_⟩
  intro c
  constructor
  · intro hc
    have hmem : (b,c)∈A.filter (fun p => p.1=b) := Finset.mem_filter.mpr ⟨hc,rfl⟩
    rw [he,Finset.mem_insert,Finset.mem_singleton] at hmem
    exact hmem.imp (congrArg Prod.snd) (congrArg Prod.snd)
  · rintro (rfl|rfl)
    · exact (Finset.mem_filter.mp hi).1
    · exact (Finset.mem_filter.mp hj).1

omit [AddCommGroup B] [AddCommGroup C] in
theorem exists_pair_graph_of_fibers (A : Finset (B × C))
    (h : ∀ b, (A.filter (fun p => p.1=b)).card=2) :
    ∃ x y : B → C, (∀ b, x b≠y b) ∧ A=twoLabels x y := by
  classical
  choose x y hxy hmem using fun b => exists_pair_over_fst A b (h b)
  refine ⟨x,y,hxy,?_⟩
  ext p
  obtain ⟨b,c⟩ := p
  simpa only [twoLabels,Finset.mem_union,mem_labels_iff] using hmem b c

theorem exists_pair_graph_of_perfect [Fintype C] {A : Finset (B × C)} (hB3 : IsB3 A)
    (hS : signedSupport A=Finset.univ) (hodd : ¬ 2 ∣ Fintype.card B)
    (hm : Fintype.card B*2=A.card) :
    ∃ x y : B → C, (∀ b,x b≠y b) ∧ A=twoLabels x y := by
  apply exists_pair_graph_of_fibers
  intro b
  have h := hall_fiber_card hB3 hS (AddMonoidHom.fst B C) (fun z => ⟨(z,0),rfl⟩)
    hodd ⟨2, hm.symm⟩ b
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos (h.trans hm.symm)

theorem pair_graph_form_of_coprime_order {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (hB3 : IsB3 A) (hS : signedSupport A=Finset.univ)
    {u v : ℕ} [Fintype (torsion G u)] [Fintype (torsion G v)]
    (hc : u.Coprime v) (hord : Fintype.card G=u*v) (hu : ¬2 ∣ u) (hm : u*2=A.card) :
    ∃ x y : torsion G u → torsion G v, (∀ i,x i≠y i) ∧
      A.image (equiv G hc hord) = twoLabels x y ∧
      IsB3 (twoLabels x y) ∧ signedSupport (twoLabels x y)=Finset.univ := by
  let e := equiv G hc hord
  have hA := isB3_image_equiv e hB3
  have hsup := support_image_equiv e hS
  have hsize : Fintype.card (torsion G u)=u := by
    simpa only [Nat.card_eq_fintype_card] using (factor_cards G hc hord).1
  have hcard : (A.image e).card=A.card := Finset.card_image_of_injective A e.injective
  obtain ⟨x,y,hxy,he⟩ := exists_pair_graph_of_perfect hA hsup (hsize.symm ▸ hu)
    (show Fintype.card (torsion G u)*2=(A.image e).card by rw [hsize,hm,hcard])
  exact ⟨x,y,hxy,he,he ▸ hA,he ▸ hsup⟩

theorem double_bijective_of_odd (hodd : ¬2 ∣ Fintype.card B) :
    Function.Bijective (fun b : B => b+b) := by
  have hinj : Function.Injective (fun b : B => b+b) := by
    intro x y h
    by_contra hn
    have hh : (x-y)+(x-y)=0 := by
      calc
        _ = (x+x)-(y+y) := by abel
        _ = 0 := sub_eq_zero.mpr h
    exact double_ne_zero_of_odd_annihilator hodd (card_nsmul_eq_zero (x := x-y))
      (sub_ne_zero.mpr hn) hh
  exact ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩

end W34HallPairGraph
