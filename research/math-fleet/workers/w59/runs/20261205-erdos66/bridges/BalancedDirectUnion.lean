import TernarySupport

/-! Ordered counts for both square-shifted base-four sets. -/

open AdditiveCombinatorics Finset
open scoped Classical

namespace Erdos66Certificates.BaseFour.Balanced

def evenShifts : Set ℕ := Set.range (fun j : ℕ => 4 ^ (j ^ 2))
def oddShifts : Set ℕ := Set.range (fun j : ℕ => 2 * 4 ^ (j ^ 2))

def X : Set ℕ := pairSums U oddShifts
def Y : Set ℕ := pairSums V evenShifts
def A : Set ℕ := X ∪ Y

noncomputable def shiftPairs (n : ℕ) : ℕ :=
  (((range (n + 1)).product (range (n + 1))).filter fun p =>
    p.1 ∈ oddShifts ∧ p.2 ∈ evenShifts ∧ p.1 + p.2 ≤ n).card

private theorem even_subset : evenShifts ⊆ U := by
  rintro _ ⟨j, rfl⟩
  exact power_thin (j ^ 2)

private theorem odd_subset : oddShifts ⊆ V := by
  rintro _ ⟨j, rfl⟩
  exact ⟨4 ^ (j ^ 2), power_thin (j ^ 2), rfl⟩

theorem mixed_eq (n : ℕ) : mixed X Y n = shiftPairs n := by
  have hud : pairSumDirect U oddShifts := by
    intro a b c d ha hb hc hd h
    exact direct ha (odd_subset hb) hc (odd_subset hd) h
  have hve : pairSumDirect V evenShifts := by
    intro a b c d ha hb hc hd h
    obtain ⟨hb', ha'⟩ := direct (even_subset hb) ha (even_subset hd) hc
      (by omega : b+a = d+c)
    exact ⟨ha', hb'⟩
  exact mixed_card_of_complements U V oddShifts evenShifts n cover direct hud hve

theorem intersection_eq : X ∩ Y = pairSums evenShifts oddShifts := by
  ext n
  constructor
  · rintro ⟨⟨u, hu, d, hd, hx⟩, v, hv, e, he, hy⟩
    obtain ⟨hu_eq, _⟩ := direct hu (odd_subset hd) (even_subset he) hv (by omega : u+d = e+v)
    exact ⟨e, he, d, hd, hu_eq ▸ hx⟩
  · rintro ⟨e, he, d, hd, hs⟩
    exact ⟨⟨e, even_subset he, d, hd, hs⟩, ⟨d, odd_subset hd, e, he, by omega⟩⟩

/-- The exact correction, including the representations shared by both colored sets. -/
theorem union_row (n : ℕ) :
    sumRep A n + sumRep (pairSums evenShifts oddShifts) n =
      2 * shiftPairs n + sumRep (X \ Y) n + sumRep (Y \ X) n := by
  simpa only [A, intersection_eq, mixed_eq] using sumRep_union_identity X Y n

theorem union_row_off_self (n : ℕ) (hx : sumRep X n = 0) (hy : sumRep Y n = 0) :
    sumRep A n = 2 * shiftPairs n := by
  simpa only [A, mixed_eq] using sumRep_union_of_no_self_pairs X Y n hx hy

/-- Any strict loss occurs at a sum of two overlap elements. -/
theorem deficit_support {n : ℕ} (h : sumRep A n < 2 * shiftPairs n) :
    n ∈ pairSums (pairSums evenShifts oddShifts) (pairSums evenShifts oddShifts) := by
  have hi := union_row n
  have hp : 0 < sumRep (pairSums evenShifts oddShifts) n := by omega
  rw [sumRep_def] at hp
  obtain ⟨⟨a, b⟩, hm⟩ := Finset.card_pos.mp hp
  obtain ⟨hs, ha, hb⟩ := Finset.mem_filter.mp hm
  exact ⟨a, ha, b, hb, Finset.HasAntidiagonal.mem_antidiagonal.mp hs⟩

private def sumImage (s t : Finset ℕ) : Finset ℕ :=
  (s.product t).image fun p => p.1 + p.2

private theorem mem_sumImage {s t : Finset ℕ} {a b n : ℕ}
    (ha : a ∈ s) (hb : b ∈ t) (hn : a+b=n) : n ∈ sumImage s t :=
  Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, hn⟩

private theorem card_sumImage (s t : Finset ℕ) : (sumImage s t).card ≤ s.card * t.card := by
  calc
    (sumImage s t).card ≤ (s.product t).card := Finset.card_image_le
    _ = s.card * t.card := Finset.card_product s t

private theorem small_index {j k : ℕ} (h : 4 ^ (j ^ 2) < (4 : ℕ) ^ (k ^ 2)) : j < k := by
  by_contra! hkj
  have hs : k ^ 2 ≤ j ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul hkj hkj
  exact (Nat.not_le_of_lt h) (Nat.pow_le_pow_right (by decide : 0 < 4) hs)

private def evenWindow (k : ℕ) : Finset ℕ :=
  (range k).image (fun j : ℕ => 4 ^ (j ^ 2))

private def oddWindow (k : ℕ) : Finset ℕ :=
  (range k).image (fun j : ℕ => 2 * 4 ^ (j ^ 2))

private theorem overlap_window {z k : ℕ} (hz : z ∈ pairSums evenShifts oddShifts)
    (hlt : z < 4 ^ (k ^ 2)) : z ∈ sumImage (evenWindow k) (oddWindow k) := by
  obtain ⟨e, ⟨i, hi⟩, d, ⟨j, hj⟩, hs⟩ := hz
  change 4 ^ (i ^ 2) = e at hi
  change 2 * 4 ^ (j ^ 2) = d at hj
  have him := small_index (by omega : 4 ^ (i ^ 2) < (4 : ℕ) ^ (k ^ 2))
  have hjm := small_index (by omega : 4 ^ (j ^ 2) < (4 : ℕ) ^ (k ^ 2))
  exact mem_sumImage
    (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr him, hi⟩)
    (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjm, hj⟩) hs

/-- Below a square-exponent cutoff, at most k^4 rows can fall below the mixed count. -/
theorem deficit_count (k : ℕ) :
    ((range (4 ^ (k ^ 2))).filter fun n => sumRep A n < 2 * shiftPairs n).card ≤ k ^ 4 := by
  let Z := sumImage (evenWindow k) (oddWindow k)
  have he : (evenWindow k).card ≤ k := calc
    (evenWindow k).card ≤ (range k).card := Finset.card_image_le
    _ = k := Finset.card_range k
  have hd : (oddWindow k).card ≤ k := calc
    (oddWindow k).card ≤ (range k).card := Finset.card_image_le
    _ = k := Finset.card_range k
  have hz : Z.card ≤ k*k := (card_sumImage _ _).trans (Nat.mul_le_mul he hd)
  have hcover : ((range (4 ^ (k ^ 2))).filter fun n => sumRep A n < 2 * shiftPairs n) ⊆
      sumImage Z Z := by
    intro n hn
    obtain ⟨hm, hbad⟩ := Finset.mem_filter.mp hn
    have hnlt := Finset.mem_range.mp hm
    obtain ⟨a, ha, b, hb, hab⟩ := deficit_support hbad
    exact mem_sumImage (overlap_window ha (by omega)) (overlap_window hb (by omega)) hab
  calc
    _ ≤ (sumImage Z Z).card := Finset.card_le_card hcover
    _ ≤ Z.card * Z.card := card_sumImage Z Z
    _ ≤ (k*k)*(k*k) := Nat.mul_le_mul hz hz
    _ = k^4 := by ring

end Erdos66Certificates.BaseFour.Balanced

#print axioms Erdos66Certificates.BaseFour.Balanced.mixed_eq
#print axioms Erdos66Certificates.BaseFour.Balanced.intersection_eq
#print axioms Erdos66Certificates.BaseFour.Balanced.union_row
#print axioms Erdos66Certificates.BaseFour.Balanced.union_row_off_self
#print axioms Erdos66Certificates.BaseFour.Balanced.deficit_support
#print axioms Erdos66Certificates.BaseFour.Balanced.deficit_count
