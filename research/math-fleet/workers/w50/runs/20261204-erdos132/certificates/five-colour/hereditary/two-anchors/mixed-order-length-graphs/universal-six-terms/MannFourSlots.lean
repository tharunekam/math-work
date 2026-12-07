import MannCoarsen

open Finset
open scoped BigOperators Classical

namespace Erdos132.MannFourSlots

private theorem add_slot {K : Type*} [Field K] {w : K} (hw : IsPrimitiveRoot w 4)
    (a b : Fin 4) : w^(a+b).val=w^a.val*w^b.val := by
  change w^((a.val+b.val)%4)=_
  rw [←pow_add]
  simpa only [←hw.eq_orderOf] using pow_mod_orderOf w (a.val+b.val)

/-- A reciprocal expression with at most four terms and four possible powered
labels has an oriented reflection on its coefficient slots. The residue-phase
shift is derived from a single nonzero slot; it is not assumed to be torsion
over any chosen auxiliary coefficient field. -/
theorem reflected {K I : Type*} [Field K] [CharZero K] [Fintype I]
    {n : ℕ} (hn : 0<n) {z : K} (hz : IsPrimitiveRoot z n)
    (u : I → K) (root : ∀i,u i^n=1) (eta : K) (etaroot : eta^n=1)
    (row : (∑ i,u i)=∑ i,eta/u i) (size : Fintype.card I≤4)
    {e : ℕ} (divide : 210∣e) {w : K} (hw : IsPrimitiveRoot w 4)
    (tag : I→Fin 4) (tags : ∀ i,u i^e=w^(tag i).val)
    (a : Fin 4) (some : (∑ i, if tag i=a then u i else 0)≠0) :
    ∃ j : Fin 4, eta^e=w^j.val ∧ ∀ k : Fin 4,
      (∑ i,if tag i=k then u i else 0) = ∑ i,if k+tag i=j then eta/u i else 0 := by
  classical
  have count : Fintype.card I+Fintype.card I≤8 := by omega
  have prod : Erdos132.Mann.primeProduct 8=210 := by decide
  have pd : Erdos132.Mann.primeProduct 8∣e := by simpa only [prod] using divide
  have nz (i) : u i≠0 := by intro h; simpa [h,hn.ne'] using root i
  have right (i : I) : (eta/u i)^n=1 := by rw [div_pow,etaroot,root,div_one]
  have eq (k : Fin 4) := Erdos132.Mann.row_sums_multiple hn hz u (fun i => eta/u i)
    root right row 8 count pd (w^k.val)
  have same (i : I) (k : Fin 4) : u i^e=w^k.val ↔ tag i=k := by
    rw [tags]
    exact ⟨fun h => Fin.ext (hw.pow_inj (tag i).isLt k.isLt h),fun h => by rw [h]⟩
  have matchRow : ∃ i : I, (eta/u i)^e=w^a.val := by
    by_contra! none
    apply some
    have h := eq a
    simp only [same,none,if_false,Finset.sum_const_zero] at h
    exact h
  obtain ⟨i,hit⟩ := matchRow
  let j := a+tag i
  have shift : eta^e=w^j.val := by
    rw [div_pow] at hit
    have m := (div_eq_iff (pow_ne_zero _ (nz i))).mp hit
    rw [tags,←add_slot hw] at m
    exact m
  refine ⟨j,shift,?_⟩
  intro k
  have reflectedTag (l : I) : (eta/u l)^e=w^k.val ↔ k+tag l=j := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ (nz l)),shift,tags,←add_slot hw]
    exact ⟨fun h => Fin.ext (hw.pow_inj (k+tag l).isLt j.isLt h.symm),fun h => by rw [h]⟩
  simpa only [same,reflectedTag] using eq k

end Erdos132.MannFourSlots

#print axioms Erdos132.MannFourSlots.reflected
