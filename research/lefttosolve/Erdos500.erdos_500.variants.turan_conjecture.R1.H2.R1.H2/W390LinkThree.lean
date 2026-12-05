import W390CleanFourCertificate
import W390LinkVC

/-! The exact upper bound on the neighborhood VC dimension of a link in a clean triple system. -/

namespace W390LinkThree

open W390CleanFour W390LinkVC

variable {V : Type*}

private def leftIndex : Fin 6 → Fin 4 := ![0,0,1,0,1,2]
private def rightIndex : Fin 6 → Fin 4 := ![1,2,2,3,3,3]

private theorem pair_mask : ∀ r : Fin 6, ∀ c : Fin 4,
    decide (c = leftIndex r ∨ c = rightIndex r) = pairMask r c := by decide +kernel

private theorem bit_value (a : Fin 2) : (decide (a.val = 1)).toNat = a.val := by
  fin_cases a <;> rfl

/-- A link cannot shatter any four columns. The quartet law applies on all slots,
so the trace witnesses need no additional distinctness assumptions. -/
theorem unshattered [DecidableEq V] {e : V → V → V → Fin 2} (clean : CleanLaw e) (p : V)
    (symm : ∀ x y, link e p x y = link e p y x) {S : Finset V} (card : 4 ≤ S.card) :
    ¬ Shattered (link e p) S := by
  classical
  intro sh
  obtain ⟨T, sub, count⟩ := Finset.exists_subset_card_eq card
  let equiv : T ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using count)
  let s (i : Fin 4) : V := (equiv.symm i).val
  have inj : Function.Injective s := Subtype.val_injective.comp equiv.symm.injective
  have mem (i : Fin 4) : s i ∈ S := sub (equiv.symm i).property
  have hits (r : Fin 6) : ∃ x : V, ∀ c : Fin 4, link e p x (s c) = pairMask r c := by
    obtain ⟨x, hx⟩ := sh {s (leftIndex r),s (rightIndex r)}
      (Finset.insert_subset (mem _) (Finset.singleton_subset_iff.mpr (mem _)))
    refine ⟨x, fun c => ?_⟩
    have result : link e p x (s c) = decide (c = leftIndex r ∨ c = rightIndex r) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, inj.eq_iff] using hx (s c) (mem c)
    exact result.trans (pair_mask r c)
  choose row trace using hits
  let t : Slot → V := ![p,s 0,s 1,s 2,s 3,row 0,row 1,row 2,row 3,row 4,row 5]
  have colAt (c : Fin 4) : t (column c) = s c := by fin_cases c <;> rfl
  have rowAt (r : Fin 6) : t (witness r) = row r := by fin_cases r <;> rfl
  let b : Bits := fun i j k => decide ((e (t i) (t j) (t k)).val = 1)
  apply impossible b
  · intro i j k l
    simpa only [b, bit_value, W390CleanFour.Legal, W390SplitLink.Legal] using
      clean (t i) (t j) (t k) (t l)
  · intro c r
    change link e p (t (column c)) (t (witness r)) = pairMask r c
    rw [colAt, rowAt]
    exact (symm (s c) (row r)).trans (trace r c)

end W390LinkThree
