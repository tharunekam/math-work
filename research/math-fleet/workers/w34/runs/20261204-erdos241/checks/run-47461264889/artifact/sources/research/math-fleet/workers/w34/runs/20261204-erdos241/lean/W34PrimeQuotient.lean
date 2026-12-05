import Mathlib

/-!
# Prime additive quotients of finite abelian groups

Cauchy's theorem makes multiplication by p noninjective. Its cokernel is a
nonzero vector space over the field with p elements, which has a surjective
coordinate functional.
-/

namespace W34PrimeQuotient

theorem exists_surjective_zmod (G : Type*) [AddCommGroup G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (hd : p ∣ Fintype.card G) :
    ∃ l : G →+ ZMod p, Function.Surjective l := by
  classical
  let m : G →+ G := nsmulAddMonoidHom p
  obtain ⟨a,ha⟩ := exists_prime_addOrderOf_dvd_card (G := G) p hd
  have ha0 : a≠0 := by
    intro he
    rw [he,addOrderOf_zero] at ha
    exact (Fact.out : p.Prime).ne_one ha.symm
  have han : m a=0 := by
    change p • a=0
    rw [← ha,addOrderOf_nsmul_eq_zero]
  have hnot : ¬ Function.Surjective m := by
    intro h
    exact ha0 ((Finite.injective_iff_surjective.mpr h) (han.trans m.map_zero.symm))
  obtain ⟨z,hz⟩ := not_forall.mp hnot
  let K := m.range
  let π := QuotientAddGroup.mk' K
  have hπ : Function.Surjective π := QuotientAddGroup.mk'_surjective K
  have hne : π z ≠0 := by
    intro he
    exact hz ((QuotientAddGroup.eq_zero_iff z).mp he)
  let _ : Module (ZMod p) (G ⧸ K) := QuotientAddGroup.zmodModule (fun x : G => ⟨x,rfl⟩)
  let B := Module.Basis.ofVectorSpace (ZMod p) (G ⧸ K)
  have hi : ∃ i, (B.repr (π z)) i ≠ 0 := by
    by_contra! h
    exact hne ((B.forall_coord_eq_zero_iff).mp h)
  obtain ⟨i,_⟩ := hi
  have hsurj : Function.Surjective (B.coord i).toAddMonoidHom := by
    intro q
    refine ⟨q • B i,?_⟩
    change B.repr (q • B i) i = q
    simp
  exact ⟨(B.coord i).toAddMonoidHom.comp π,hsurj.comp hπ⟩

end W34PrimeQuotient
