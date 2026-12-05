import FormalConjectures.ErdosProblems.«66»

/-! Evaluate the registered ordered representation counts of a finite witness
by counting its eligible first coordinates, optionally testing partners by a bit mask. -/

open AdditiveCombinatorics Finset

namespace Erdos66Certificates

theorem sumRep_finset_row (S : Finset ℕ) (n : ℕ) :
    sumRep (S : Set ℕ) n = (S.filter fun a => a ≤ n ∧ n-a ∈ S).card := by
  classical
  rw [sumRep_def]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hdiag,hx,hy⟩ := Finset.mem_filter.mp hp
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hdiag
    have he : n-p.1 = p.2 := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hx, by omega, he.symm ▸ Finset.mem_coe.mp hy⟩
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    have h₁ : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
    have h₂ : c+d=n := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hq).1
    change a=c at he
    exact Prod.ext he (by change b=d; omega)
  · intro a ha
    obtain ⟨hS,hle,hp⟩ := Finset.mem_filter.mp ha
    refine ⟨(a,n-a), Finset.mem_filter.mpr ⟨?_, Finset.mem_coe.mpr hS, Finset.mem_coe.mpr hp⟩, rfl⟩
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by change a+(n-a)=n; omega)

theorem sumRep_finset_row_mask (S : Finset ℕ) (n mask : ℕ)
    (hm : ∀ i ≤ n, i ∈ S ↔ mask.testBit i = true) :
    sumRep (S : Set ℕ) n = (S.filter fun a => a ≤ n ∧ mask.testBit (n-a) = true).card := by
  rw [sumRep_finset_row]
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter]
  rw [hm (n-a) (Nat.sub_le n a)]

end Erdos66Certificates

#print axioms Erdos66Certificates.sumRep_finset_row
#print axioms Erdos66Certificates.sumRep_finset_row_mask
