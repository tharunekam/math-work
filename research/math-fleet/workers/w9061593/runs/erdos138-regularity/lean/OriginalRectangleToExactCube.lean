import Mathlib

namespace OMA.OriginalChartCover
open Finset
open scoped BigOperators

/-- Given any rectangle whose sides lie between K and 2K, translate a
genuine K-cube inside it. At least one corner cube contains a 2^(-n)
share of the total actual marked sites, including all boundary marks. -/
theorem exact_cube_from_comparable_rectangle {I : Type*} [Fintype I]
    (K : ℕ) (len : I → ℕ) (large : ∀ i, K ≤ len i) (small : ∀ i, len i ≤ 2*K)
    (marked : Finset ((i : I) → Fin (len i))) :
    ∃ (start : I → ℕ) (kept : Finset (I → Fin K)),
      (∀ i, start i+K ≤ len i) ∧
      (∀ j ∈ kept, ∀ x : (i : I) → Fin (len i),
        (∀ i, (x i).val=start i+(j i).val) → x ∈ marked) ∧
      marked.card ≤ 2^(Fintype.card I)*kept.card := by
  classical
  let start (b : I → Bool) (i : I) := if b i then len i-K else 0
  have fit (b : I → Bool) (i : I) : start b i+K ≤ len i := by
    cases h : b i
    · simpa [start,h] using large i
    · simp [start,h,Nat.sub_add_cancel (large i)]
  let point (b : I → Bool) (j : I → Fin K) (i : I) : Fin (len i) :=
    ⟨start b i+(j i).val, (Nat.add_lt_add_left (j i).isLt _).trans_le (fit b i)⟩
  let localMarks (b : I → Bool) := univ.filter (fun j => point b j ∈ marked)
  have hit (x : (i : I) → Fin (len i)) :
      ∃ (b : I → Bool) (j : I → Fin K), point b j=x := by
    let b (i : I) := decide (K ≤ (x i).val)
    have bounds (i : I) : start b i ≤ (x i).val ∧ (x i).val-start b i < K := by
      have top := (x i).isLt
      have cap := small i
      have base := large i
      by_cases inside : K ≤ (x i).val
      · simp [start, b, inside] <;> omega
      · simp [start, b, inside] <;> omega
    let j (i : I) : Fin K := ⟨(x i).val-start b i, (bounds i).2⟩
    refine ⟨b,j,?_⟩
    funext i
    exact Fin.ext (Nat.add_sub_of_le (bounds i).1)
  have cover : marked ⊆ univ.biUnion (fun b : I → Bool => (localMarks b).image (point b)) := by
    intro x hx
    obtain ⟨b,j,hj⟩ := hit x
    exact mem_biUnion.mpr ⟨b, mem_univ _, mem_image.mpr
      ⟨j, mem_filter.mpr ⟨mem_univ _, hj.symm ▸ hx⟩, hj⟩⟩
  obtain ⟨b, _, best⟩ := exists_max_image (univ : Finset (I → Bool))
    (fun x => (localMarks x).card) univ_nonempty
  refine ⟨start b, localMarks b, fit b, ?_, ?_⟩
  · intro j hj x coords
    have same : point b j=x := funext (fun i => Fin.ext (coords i).symm)
    exact same ▸ (mem_filter.mp hj).2
  · calc
      marked.card ≤ _ := Finset.card_le_card cover
      _ ≤ ∑ c : I → Bool, ((localMarks c).image (point c)).card := Finset.card_biUnion_le
      _ ≤ ∑ _c : I → Bool, (localMarks b).card := Finset.sum_le_sum (fun c _ =>
        Finset.card_image_le.trans (best c (mem_univ c)))
      _ = _ := by simp [Fintype.card_fun]

end OMA.OriginalChartCover
