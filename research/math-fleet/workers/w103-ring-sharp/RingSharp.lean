import FactorOrientation
import RingColors

/-! The smaller of the ideal and its quotient controls how many common
columns a full-fiber multiplication table can have without a quadrilateral. -/
namespace Ramsey552.RingSharp

variable {R : Type u} [CommRing R] [Fintype R]

/-- A nonzero nonunit yields complementary color-set sizes whose product
is the ring order. A color collision in one direction annihilates a row
difference by a column difference. -/
theorem factor_colors (a : R) (nz : a≠0) (nu : ¬IsUnit a) :
    ∃ (r s : Nat) (A : R→Fin r) (B : R→Fin s), r*s=Fintype.card R ∧ 2≤r ∧ 2≤s ∧
      ∀ x y u v, A x=A y → B u=B v → (y-x)*(v-u)=0 := by
  classical
  let I : Ideal R := Ideal.span {a}
  letI : Fintype I := Fintype.ofFinite I
  letI : Finite (R ⧸ I) := Finite.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  letI : Fintype (R ⧸ I) := Fintype.ofFinite (R ⧸ I)
  let q := Ideal.Quotient.mk I
  let mult (v : R) : I := ⟨a*v,Ideal.mem_span_singleton.mpr ⟨v,rfl⟩⟩
  refine ⟨Fintype.card (R ⧸ I), Fintype.card I,
    fun x=>(Fintype.equivFin (R ⧸ I)) (q x), fun x=>(Fintype.equivFin I) (mult x),?_,?_,?_,?_⟩
  · rw [Nat.mul_comm]
    simpa only [Nat.card_eq_fintype_card] using (Submodule.card_eq_card_quotient_mul_card I).symm
  · apply Fintype.one_lt_card_iff.mpr
    refine ⟨q 1,0,?_⟩
    intro eq
    have mem : (1:R)∈I := Ideal.Quotient.eq_zero_iff_mem.mp eq
    exact nu (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp mem))
  · apply Fintype.one_lt_card_iff.mpr
    exact ⟨⟨a,Ideal.mem_span_singleton_self a⟩,0,fun eq => nz (congrArg Subtype.val eq)⟩
  · intro x y u v hA hB
    exact RingColors.collision a x y u v ((Fintype.equivFin _).injective hA)
      (congrArg Subtype.val ((Fintype.equivFin I).injective hB))

private theorem difference {x y u v : R} (h : (y-x)*(v-u)=0) : y*u-x*u=y*v-x*v := by
  apply sub_eq_zero.mp
  calc
    (y*u-x*u)-(y*v-x*v) = -((y-x)*(v-u)) := by ring
    _ = 0 := by rw [h,neg_zero]

/-- If there are more than half as many classes as ring elements, overlap
above the square root of the ring order forces a quadrilateral. The
labelling need not be injective and the class edges need not be symmetric. -/
theorem nonfield [Nontrivial R] (nf : ¬IsField R) {t k : Nat}
    (rows : Fintype.card R<2*t) (columns : t+(Fintype.card R).sqrt<2*k)
    (L : Fin t→R) (E : Fin t→Fin t→Prop) [DecidableRel E]
    (degree : ∀ i, k≤(List.finRange t).countP (fun j=>decide (E i j))) :
    ∃ x y z w : DenseTable.Vertex t R, x≠y ∧ z≠w ∧
      DenseTable.Adj (·+·) (fun a b=>L a*L b) E x z ∧ DenseTable.Adj (·+·) (fun a b=>L a*L b) E y z ∧
      DenseTable.Adj (·+·) (fun a b=>L a*L b) E x w ∧ DenseTable.Adj (·+·) (fun a b=>L a*L b) E y w := by
  obtain ⟨a,nz,nu⟩ := RingColors.nonunit_of_not_isField nf
  obtain ⟨r,s,A,B,size,hr,hs,collision⟩ := factor_colors a nz nu
  refine FactorOrientation.witness size hr hs rows columns (0:R) (·+·) (·-·)
    zero_add sub_add_cancel (fun i j=>L i*L j) E (fun i=>A (L i)) (fun i=>B (L i)) ?_ ?_ degree
  · intro i j u v hA hB
    exact difference (collision (L i) (L j) (L u) (L v) hA hB)
  · intro i j u v hB hA
    apply difference
    rw [mul_comm]
    exact collision (L u) (L v) (L i) (L j) hA hB

#print axioms factor_colors
#print axioms nonfield
end Ramsey552.RingSharp
