import Mathlib

/-!
# Prime additive quotients of finite abelian groups

Cauchy's theorem makes multiplication by p noninjective. Its cokernel is a
nonzero vector space over the field with p elements, which has a surjective
coordinate functional.
-/

namespace W34PrimeQuotient

theorem exists_surjective_of_nonzero_vector (k : Type*) {V : Type*} [Field k]
    [AddCommGroup V] [Module k V] {v : V} (hv : v ≠ 0) :
    ∃ l : V →+ k, Function.Surjective l := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one k hv
  refine ⟨f.toAddMonoidHom,?_⟩
  intro a
  refine ⟨a • v,?_⟩
  change f (a • v) = a
  rw [map_smul,hf,smul_eq_mul,mul_one]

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
  obtain ⟨l,hl⟩ := exists_surjective_of_nonzero_vector (ZMod p) (V := G ⧸ K) hne
  exact ⟨l.comp π, hl.comp hπ⟩

end W34PrimeQuotient
