import Mathlib.Data.Nat.ChineseRemainder
import Mathlib

namespace Erdos203Work.ExteriorCapacity

/-- Fewer than q sets of at most q points cannot exhaust a q-by-q field
even after one additional distinguished point is discarded. -/
theorem escape_coordinate {ι : Type*} {q : ℕ} (hq : 2 ≤ q)
    (I : Finset ι) (bad : ι → Finset (Fin q × Fin q)) (center : Fin q × Fin q)
    (few : I.card < q) (sizes : ∀ i ∈ I, (bad i).card ≤ q) :
    ∃ z : Fin q × Fin q, z ≠ center ∧ ∀ i ∈ I, z ∉ bad i := by
  classical
  let U := I.biUnion bad
  have hu : U.card ≤ I.card * q := Finset.card_biUnion_le_card_mul I bad q sizes
  have hm := Nat.mul_le_mul_right q (show I.card + 1 ≤ q by omega)
  simp only [Nat.add_mul, one_mul] at hm
  have hi := Finset.card_insert_le center U
  have ht : (insert center U).card < (Finset.univ : Finset (Fin q × Fin q)).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  refine ⟨z, ?_, ?_⟩
  · intro he
    apply hz
    simp [he]
  · intro i hi hz'
    apply hz
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hi, hz'⟩)

/-- Independently chosen escaping residues, including one distinguished low
modulus, are realized by two natural exponents. The local predicate is
arbitrary and may include avoidance of the origin. -/
theorem simultaneous_escape {ι : Type*} (S : Finset ι)
    (m : ι → ℕ) (allowed : ι → ℕ → ℕ → Prop)
    (hn : ∀ i ∈ S, m i ≠ 0)
    (pairwise : (↑S : Set ι).Pairwise (Function.onFun Nat.Coprime m))
    (loc : ∀ i, ∃ x y, allowed i x y) :
    ∃ k l : ℕ, ∀ i ∈ S, ∃ x y, allowed i x y ∧ k ≡ x [MOD m i] ∧ l ≡ y [MOD m i] := by
  classical
  choose x y hxy using loc
  let K := Nat.chineseRemainderOfFinset x m S hn pairwise
  let L := Nat.chineseRemainderOfFinset y m S hn pairwise
  exact ⟨K.val, L.val, fun i hi => ⟨x i, y i, hxy i, K.property i hi, L.property i hi⟩⟩

end Erdos203Work.ExteriorCapacity
