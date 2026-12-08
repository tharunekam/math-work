import OriginalSquareRootThreeSampling

open Finset MeasureTheory Real
open scoped BigOperators

namespace E138Regularity.GowersIndicatorTransfer

def physicalAP (a d L : ℕ) : Finset ℕ := (Finset.range L).image (fun i => a+i*d)

def physicalTriple {p : ℕ} (u : Fin p × Fin p × Fin p) : Finset ℕ :=
  physicalAP u.1.val (u.2.1.val+1) (u.2.2.val+1)

/-- Every nonempty ordinary AP in the actual residue representative range has one of
exactly p³ candidate parameter triples, even for singletons of arbitrarily large named step. -/
theorem bounded_ordinary_ap_has_triple {p a d L : ℕ} (positive : 0 < d)
    (occupied : (physicalAP a d L).Nonempty) (inside : physicalAP a d L ⊆ Finset.range p) :
    ∃ u : Fin p × Fin p × Fin p, physicalTriple u = physicalAP a d L := by
  have lenPos : 0 < L := by
    by_contra! no
    have zero : L = 0 := by omega
    simpa [zero,physicalAP] using occupied
  have point {i : ℕ} (h : i < L) : a + i*d < p :=
    Finset.mem_range.mp (inside (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr h,rfl⟩))
  have first : a < p := by simpa using point (i := 0) lenPos
  have last := point (i := L-1) (by omega)
  have product : L-1 ≤ (L-1)*d := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (L-1) (show 1 ≤ d by omega)
  have length : L-1 < p := by omega
  have restore : L-1+1 = L := by omega
  by_cases isOne : L = 1
  · refine ⟨(⟨a,first⟩,⟨0,by omega⟩,⟨L-1,length⟩),?_⟩
    simp [physicalTriple,physicalAP,isOne]
  · have second := point (i := 1) (by omega)
    simp only [Nat.one_mul] at second
    refine ⟨(⟨a,first⟩,⟨d-1,by omega⟩,⟨L-1,length⟩),?_⟩
    change physicalAP a (d-1+1) (L-1+1) = physicalAP a d L
    rw [restore,show d-1+1=d by omega]

def physicalAPTest {p : ℕ} (u : Fin p × Fin p × Fin p) : Finset (Fin p) :=
  Finset.univ.filter fun x => x.val ∈ physicalTriple u

theorem physicalAPTest_nonempty {p : ℕ} (u : Fin p × Fin p × Fin p) : (physicalAPTest u).Nonempty := by
  refine ⟨u.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  apply Finset.mem_image.mpr
  exact ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _),by simp⟩

/-- The genuine product measure controls every future original AP simultaneously. Each
parameter triple is counted once; repeated and truncated triple tests cause no error. -/
theorem all_bounded_ordinary_indicator_tests {p : ℕ} (F : Fin p → ℝ) (bounded : ∀ i, |F i| ≤ 1)
    (L : ℝ) (hL : 0 ≤ L) :
    (physicalSamplingMeasure F bounded).real
      (⋃ u : Fin p × Fin p × Fin p, {z | √(3*((physicalAPTest u).card:ℝ)*L) ≤
        |∑ i ∈ physicalAPTest u, (sampledBit (z i)-(F i+1)/2)|}) ≤
      (p:ℝ)^3 * (2*Real.exp (-6*L)) := by
  let bad (u : Fin p × Fin p × Fin p) := {z | √(3*((physicalAPTest u).card:ℝ)*L) ≤
    |∑ i ∈ physicalAPTest u, (sampledBit (z i)-(F i+1)/2)|}
  let μ := physicalSamplingMeasure F bounded
  change μ.real (⋃ u, bad u) ≤ _
  calc
    _ ≤ ∑ u, μ.real (bad u) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _u : Fin p × Fin p × Fin p, (2*Real.exp (-6*L)) := by
      apply Finset.sum_le_sum
      intro u _
      exact actual_square_root_three_indicator_tail F bounded (physicalAPTest u)
        (physicalAPTest_nonempty u) L hL
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
      ring

end E138Regularity.GowersIndicatorTransfer
