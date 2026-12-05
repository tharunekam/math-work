import RegularChordAngles
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card

namespace Erdos132.RegularChordOrder

open Finset
open scoped Classical

noncomputable def crossSpectrum (n p : ℕ) (r s : ℝ) : Finset ℝ :=
  (range n).image (sqChord n p r s)

noncomputable def internalSpectrum (n : ℕ) (r : ℝ) : Finset ℝ :=
  ((range n).erase 0).image (sqChord n 0 r r)

noncomputable def crossList (n p : ℕ) (r s : ℝ) : List ℝ :=
  List.ofFn (fun i : Fin (count n p) => sqChord n p r s i.val)

noncomputable def internalList (n : ℕ) (r : ℝ) : List ℝ :=
  List.ofFn (fun i : Fin (n/2) => sqChord n 0 r r (i.val+1))

private def successorIndex (n : ℕ) (i : Fin (n/2)) : Fin (count n 0) :=
  ⟨i.val+1, by rw [count_zero]; have hi := i.isLt; omega⟩

theorem internal_strict {n : ℕ} {r : ℝ} (hn : 0 < n) (hr : 0 < r) :
    StrictMono (fun i : Fin (n/2) => sqChord n 0 r r (i.val+1)) := by
  intro i j h
  have mono := chord_strict (n := n) (p := 0) (r := r) (s := r) hn (by decide) hr hr
  exact @mono (successorIndex n i) (successorIndex n j)
    (Nat.add_lt_add_right (show i.val < j.val from h) 1)

theorem cross_sorted {n p : ℕ} {r s : ℝ} (hn : 0 < n) (hp : p ≤ 1) (hr : 0 < r) (hs : 0 < s) :
    (crossList n p r s).Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr (chord_strict hn hp hr hs)

theorem internal_sorted {n : ℕ} {r : ℝ} (hn : 0 < n) (hr : 0 < r) :
    (internalList n r).Pairwise (· < ·) :=
  List.pairwise_ofFn.mpr (internal_strict hn hr)

theorem cross_length (n p : ℕ) (r s : ℝ) : (crossList n p r s).length = count n p := by
  simp [crossList]

theorem internal_length (n : ℕ) (r : ℝ) : (internalList n r).length = n/2 := by
  simp [internalList]

/-- Every residue has the same squared chord as a unique representative whenever
the radii are positive. The equality of images itself also holds at radius zero. -/
theorem cross_image {n p : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (r s : ℝ) :
    crossSpectrum n p r s = univ.image (fun i : Fin (count n p) => sqChord n p r s i.val) := by
  unfold crossSpectrum
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,same⟩ := representative hn hp (mem_range.mp hk)
    exact mem_image.mpr ⟨j,mem_univ _,by simp only [sqChord,same]⟩
  · intro hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    have bound := j.isLt
    unfold count at bound
    exact mem_image.mpr ⟨j.val,mem_range.mpr (by omega),rfl⟩

theorem internal_image {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    internalSpectrum n r = univ.image (fun i : Fin (n/2) => sqChord n 0 r r (i.val+1)) := by
  unfold internalSpectrum
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨nonzero,member⟩ := mem_erase.mp hk
    have kn := mem_range.mp member
    obtain ⟨j,which,same⟩ := representative (p := 0) hn (by decide) kn
    have jp : 0 < j.val := by rcases which with e | e <;> omega
    have bound : j.val < n/2+1 := j.isLt.trans_le (count_zero n).le
    let i : Fin (n/2) := ⟨j.val-1,by omega⟩
    have next : i.val+1=j.val := by dsimp [i]; omega
    exact mem_image.mpr ⟨i,mem_univ _,by simp only [next,sqChord,same]⟩
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have bound := i.isLt
    exact mem_image.mpr ⟨i.val+1,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩,rfl⟩

theorem cross_list_spectrum {n p : ℕ} (hn : 2 ≤ n) (hp : p ≤ 1) (r s : ℝ) :
    (crossList n p r s).toFinset = crossSpectrum n p r s := by
  rw [cross_image hn hp]
  ext x
  simp only [crossList,List.mem_toFinset,List.mem_ofFn',Set.mem_range,mem_image,mem_univ,true_and]

theorem internal_list_spectrum {n : ℕ} (hn : 2 ≤ n) (r : ℝ) :
    (internalList n r).toFinset = internalSpectrum n r := by
  rw [internal_image hn]
  ext x
  simp only [internalList,List.mem_toFinset,List.mem_ofFn',Set.mem_range,mem_image,mem_univ,true_and]

theorem cross_card {n p : ℕ} {r s : ℝ} (hn : 2 ≤ n) (hp : p ≤ 1) (hr : 0 < r) (hs : 0 < s) :
    (crossSpectrum n p r s).card = count n p := by
  rw [cross_image hn hp,card_image_of_injective _ (chord_strict (n := n) (by omega) hp hr hs).injective]
  simp

theorem internal_card {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr : 0 < r) :
    (internalSpectrum n r).card = n/2 := by
  rw [internal_image hn,card_image_of_injective _ (internal_strict (n := n) (by omega) hr).injective]
  simp

end Erdos132.RegularChordOrder

#print axioms Erdos132.RegularChordOrder.internal_strict
#print axioms Erdos132.RegularChordOrder.cross_sorted
#print axioms Erdos132.RegularChordOrder.internal_sorted
#print axioms Erdos132.RegularChordOrder.cross_length
#print axioms Erdos132.RegularChordOrder.internal_length
#print axioms Erdos132.RegularChordOrder.cross_image
#print axioms Erdos132.RegularChordOrder.internal_image
#print axioms Erdos132.RegularChordOrder.cross_list_spectrum
#print axioms Erdos132.RegularChordOrder.internal_list_spectrum
#print axioms Erdos132.RegularChordOrder.cross_card
#print axioms Erdos132.RegularChordOrder.internal_card
