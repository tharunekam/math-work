import BosePhaseWindow
import BoseChosenGenerator
import CertifiedTraceNorm

namespace W91.CertifiedPhaseWindow

open W91.BosePhaseWindow W91.BoseQuarticField

private theorem states_map {F K : Type*} [Field F] [Field K] (f : F →+* K)
    (t n u v : F) (i : ℕ) :
    states (f t) (f n) (f u) (f v) i =
      (f ((states t n u v i).1), f ((states t n u v i).2)) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [states, ih, map_sub, map_mul]

/-- A primitive quadratic factor and an explicitly checked recurrence window
over the finite base field certify a Sidon bound for an integer interval. -/
theorem interval_of_checks {F : Type*} [Field F] [Fintype F]
    (q : ℕ) (hq : 2 ≤ q) (hcard : Fintype.card F = q) (t n u v : F)
    (hc : W91.FiniteRingCertificate.checks
      (QuadraticAlgebra.omega : QuadraticAlgebra F (-n) t) (q^2-1))
    (huv : u ≠ 0 ∨ v ≠ 0) (L : ℕ) (hL : L ≤ q^2-1)
    (havoid : ∀ i : Fin L, (states t n u v i.val).1 ≠ 1) :
    q ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (q^2-1-L)) := by
  classical
  let E := QuadraticAlgebra F (-n) t
  let x : E := QuadraticAlgebra.omega
  let m := q^2-1
  have hqF : 1 < Fintype.card F := by omega
  have hqpos : 0 < q := by omega
  have hsize : (Fintype.card F)^2 = m+1 := by
    rw [hcard]
    exact (Nat.sub_add_cancel (show 0 < q^2 by positivity)).symm
  have hlt : Fintype.card F < m := by
    have htwo : 2 ≤ Fintype.card F := hqF
    have hmul := Nat.mul_le_mul_right (Fintype.card F) htwo
    rw [pow_two] at hsize
    omega
  have hm : 0 < m := by omega
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨hf,ho⟩ := W91.QuadraticRingCertificate.field_and_order t n m hm hsize hc
  let : Field E := hf.toField
  let eprod := QuadraticAlgebra.equivProd (-n) t
  let : Fintype E := Fintype.ofEquiv (F × F) eprod.symm
  have hE : Fintype.card E = (Fintype.card F)^2 := by
    calc
      Fintype.card E = Fintype.card (F × F) := Fintype.card_congr eprod
      _ = (Fintype.card F)^2 := by rw [Fintype.card_prod, pow_two]
  have hp : IsPrimitiveRoot x m := IsPrimitiveRoot.iff_orderOf.mpr ho
  have hx0 : x ≠ 0 := by
    intro he
    have hh := hp.pow_eq_one
    rw [he, zero_pow hm.ne'] at hh
    exact zero_ne_one hh
  have hEc : Fintype.card E-1=m := by omega
  obtain ⟨e,he⟩ := W91.BoseChosenGenerator.exists_phase_equiv m hEc x hx0 hp
  let y : E := x^(Fintype.card F)
  let σ := conjugation F E hE
  have hsx : σ x = y := rfl
  have hsy : σ y = x := by
    change (x^(Fintype.card F))^(Fintype.card F) = x
    rw [← pow_mul, ← pow_two, ← hE]
    exact FiniteField.pow_card x
  have hxy : x ≠ y := by
    intro h
    have heq : x^(Fintype.card F) = x^1 := by simpa only [pow_one] using h.symm
    have hi : Fintype.card F = 1 := hp.pow_inj hlt (by omega) heq
    omega
  obtain ⟨ht,hn⟩ := W91.CertifiedTraceNorm.trace_norm_of_checks t n m hm hqF hsize hc
  change x+y = algebraMap F E t at ht
  change x*y = algebraMap F E n at hn
  have hbase : algebraMap F E u ≠ 0 ∨ algebraMap F E v ≠ 0 := by
    rcases huv with hu | hv
    · exact Or.inl (by simpa only [map_zero] using (algebraMap F E).injective.ne hu)
    · exact Or.inr (by simpa only [map_zero] using (algebraMap F E).injective.ne hv)
  have hwindow (i : ℕ) (hi : i < L) :
      (states (x+y) (x*y) (algebraMap F E u) (algebraMap F E v) i).1 ≠ 1 := by
    rw [ht, hn, states_map]
    simpa only [map_one] using (algebraMap F E).injective.ne (havoid ⟨i,hi⟩)
  have hres := interval_of_states F e σ (conjugation_base F E hE) x y
    (algebraMap F E u) (algebraMap F E v) he hxy hsx hsy
    (conjugation_base F E hE u) (conjugation_base F E hE v) hbase L hL hwindow
  simpa only [hcard] using hres

end W91.CertifiedPhaseWindow
