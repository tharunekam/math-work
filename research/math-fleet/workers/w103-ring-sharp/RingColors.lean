import Mathlib.Algebra.Field.IsField
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Ring

/-! A proper nonzero principal ideal gives two small colorings of a finite
commutative ring. Equal row and column colors force a repeated difference
in its multiplication table. -/
namespace Ramsey552.RingColors

variable {R : Type*} [CommRing R]

/-- The product of a row difference in aR and a column difference annihilated
by a vanishes, including in rings of non-prime-power order. -/
theorem collision (a x y u v : R)
    (row : Ideal.Quotient.mk (Ideal.span {a}) x = Ideal.Quotient.mk (Ideal.span {a}) y)
    (col : a*u=a*v) : (y-x)*(v-u)=0 := by
  have mem : y-x ∈ Ideal.span ({a} : Set R) :=
    (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I:=Ideal.span {a}) y x).mp row.symm
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp mem
  have killed : a*(v-u)=0 := by rw [mul_sub,←col,sub_self]
  rw [hb,mul_comm a b,mul_assoc,killed,mul_zero]

/-- Positive-size color sets for the multiplication table, both at most half
the size of the original ring. -/
def HasColors (R : Type*) [CommRing R] [Fintype R] : Prop :=
  ∃ (r s : Nat) (row : R → Fin r) (col : R → Fin s),
    2*r≤Fintype.card R ∧ 2*s≤Fintype.card R ∧
    ∀ x y u v, row x=row y → col u=col v → y*u-x*u=y*v-x*v

theorem of_nonunit [Fintype R] (a : R) (nz : a≠0) (nu : ¬IsUnit a) : HasColors R := by
  classical
  let I : Ideal R := Ideal.span {a}
  letI : Fintype I := Fintype.ofFinite I
  letI : Finite (R ⧸ I) := Finite.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  letI : Fintype (R ⧸ I) := Fintype.ofFinite (R ⧸ I)
  let r := Fintype.card (R ⧸ I)
  let s := Fintype.card I
  let mult (v : R) : I := ⟨a*v,Ideal.mem_span_singleton.mpr ⟨v,rfl⟩⟩
  let q := Ideal.Quotient.mk I
  have s2 : 2≤s := (Fintype.one_lt_card_iff (α:=I)).mpr
    ⟨⟨a,Ideal.mem_span_singleton_self a⟩,0,fun h => nz (congrArg Subtype.val h)⟩
  have r2 : 2≤r := (Fintype.one_lt_card_iff (α:=R ⧸ I)).mpr ⟨q 1,0,by
    intro h
    have mem : (1:R) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
    exact nu (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp mem))⟩
  have size : Fintype.card R=s*r := by
    simpa only [Nat.card_eq_fintype_card] using Submodule.card_eq_card_quotient_mul_card I
  refine ⟨r,s,fun x=>(Fintype.equivFin (R ⧸ I)) (q x),fun x=>(Fintype.equivFin I) (mult x),?_,?_,?_⟩
  · rw [size]
    exact Nat.mul_le_mul_right r s2
  · rw [size,Nat.mul_comm s r]
    exact Nat.mul_le_mul_right s r2
  · intro x y u v hr hc
    have er : q x=q y := (Fintype.equivFin (R ⧸ I)).injective hr
    have ec : mult u=mult v := (Fintype.equivFin I).injective hc
    have h := collision a x y u v er (congrArg Subtype.val ec)
    apply sub_eq_zero.mp
    calc
      (y*u-x*u)-(y*v-x*v) = -((y-x)*(v-u)) := by ring
      _ = 0 := by rw [h,neg_zero]

theorem nonunit_of_not_isField [Nontrivial R] (h : ¬IsField R) :
    ∃ a : R, a≠0 ∧ ¬IsUnit a := by
  classical
  by_contra none
  apply h
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro a ha
  have unit : IsUnit a := Classical.byContradiction (fun bad => none ⟨a,ha,bad⟩)
  obtain ⟨u,rfl⟩ := unit
  exact ⟨↑u⁻¹,by simp⟩

theorem of_not_isField [Nontrivial R] [Fintype R] (h : ¬IsField R) : HasColors R := by
  obtain ⟨a,nz,nu⟩ := nonunit_of_not_isField h
  exact of_nonunit a nz nu

#print axioms collision
#print axioms of_nonunit
#print axioms nonunit_of_not_isField
#print axioms of_not_isField
end Ramsey552.RingColors
