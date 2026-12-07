import Mathlib

namespace OeisA271648

/-- Number of surplus indices in the half-open prefix [0,t). -/
def extrasBefore (f : Nat → Bool) (t : Nat) : Nat :=
  ((Finset.range t).filter fun i => f i = true).card

/-- Zero-based retained rank at an index which is not surplus. -/
def retainedIdx (f : Nat → Bool) (i : Nat) : Nat := i - extrasBefore f i

def retainedSet (f : Nat → Bool) (t : Nat) : Finset Nat :=
  (Finset.range t).filter fun i => f i ≠ true

@[simp] theorem extrasBefore_zero (f : Nat → Bool) : extrasBefore f 0 = 0 := by
  simp [extrasBefore]

theorem extrasBefore_succ (f : Nat → Bool) (t : Nat) :
    extrasBefore f (t+1) = extrasBefore f t + (f t).toNat := by
  unfold extrasBefore
  rw [Finset.range_add_one]
  cases he : f t <;> simp [he, Finset.filter_insert]

theorem extrasBefore_le (f : Nat → Bool) (t : Nat) : extrasBefore f t ≤ t := by
  simpa [extrasBefore] using Finset.card_filter_le (Finset.range t) (fun i => f i = true)

theorem extrasBefore_mono (f : Nat → Bool) : Monotone (extrasBefore f) :=
  monotone_nat_of_le_succ fun t => by rw [extrasBefore_succ]; omega

theorem retainedIdx_succ (f : Nat → Bool) (t : Nat) :
    retainedIdx f (t+1) = retainedIdx f t + (!f t).toNat := by
  have hl := extrasBefore_le f t
  unfold retainedIdx
  rw [extrasBefore_succ]
  cases he : f t <;> simp [he] <;> omega

theorem retainedIdx_mono (f : Nat → Bool) : Monotone (retainedIdx f) :=
  monotone_nat_of_le_succ fun t => by rw [retainedIdx_succ]; omega

/-- A required retained partner lying on or after the cut has a fresh rank. -/
theorem retainedIdx_fresh (f : Nat → Bool) {t j : Nat} (ht : t ≤ j) :
    -(extrasBefore f t : ℤ) < (retainedIdx f j : ℤ) + 1 - (t : ℤ) := by
  have h0 := extrasBefore_le f t
  have hm : t - extrasBefore f t ≤ retainedIdx f j := retainedIdx_mono f ht
  omega

theorem retainedIdx_fresh_iff (f : Nat → Bool) {t j : Nat} (hj : f j = false) :
    (-(extrasBefore f t : ℤ) < (retainedIdx f j : ℤ) + 1 - (t : ℤ)) ↔ t ≤ j := by
  refine ⟨?_, retainedIdx_fresh f⟩
  intro hf
  by_contra hh
  have hlt : j+1 ≤ t := by omega
  have hm : retainedIdx f (j+1) ≤ t - extrasBefore f t := retainedIdx_mono f hlt
  rw [retainedIdx_succ, hj] at hm
  simp only [Bool.not_false, Bool.toNat_true] at hm
  have h0 := extrasBefore_le f t
  omega

private theorem partition (f : Nat → Bool) (t : Nat) :
    extrasBefore f t + (retainedSet f t).card = t := by
  simpa [extrasBefore, retainedSet] using
    Finset.card_filter_add_card_filter_not (s := Finset.range t) (fun i => f i = true)

theorem retainedIdx_eq_card (f : Nat → Bool) (i : Nat) :
    retainedIdx f i = (retainedSet f i).card := by
  have := partition f i
  unfold retainedIdx
  omega

theorem extrasBefore_congr {f g : Nat → Bool} {t : Nat}
    (hf : ∀ i < t, f i = g i) : extrasBefore f t = extrasBefore g t := by
  unfold extrasBefore
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [hf i (Finset.mem_range.mp hi)]

/-- The three (or, generally, N-k) omitted indices of an embedding. -/
def embExtras {N k : Nat} (r : Fin k → Fin N) (i : Nat) : Bool :=
  if i < N then decide (¬ ∃ j, (r j).val = i) else false

theorem embExtras_false_iff {N k : Nat} (r : Fin k → Fin N) {i : Nat} (hi : i < N) :
    embExtras r i = false ↔ ∃ j, (r j).val = i := by
  simp [embExtras, hi]

@[simp] theorem embExtras_apply {N k : Nat} (r : Fin k → Fin N) (j : Fin k) :
    embExtras r (r j).val = false :=
  (embExtras_false_iff r (r j).isLt).mpr ⟨j, rfl⟩

private theorem retained_image {N k : Nat} (r : Fin k → Fin N) (t : Nat) (ht : t ≤ N) :
    retainedSet (embExtras r) t =
      (Finset.univ.filter (fun j : Fin k => (r j).val < t)).image (fun j => (r j).val) := by
  ext i
  constructor
  · intro hi
    obtain ⟨hit, hn⟩ := Finset.mem_filter.mp hi
    have hil := Finset.mem_range.mp hit
    have hfalse : embExtras r i = false := by
      cases hx : embExtras r i <;> simp_all
    obtain ⟨j, hj⟩ := (embExtras_false_iff r (by omega)).mp hfalse
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hj] using hil⟩, hj⟩
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hj).2, by simp⟩

theorem extrasBefore_embExtras {N k : Nat} {r : Fin k → Fin N} (hr : StrictMono r) :
    extrasBefore (embExtras r) N = N-k := by
  have hcard : (retainedSet (embExtras r) N).card = k := by
    rw [retained_image r N le_rfl, Finset.card_image_of_injective _ (fun _ _ h => hr.injective (Fin.ext h))]
    have hfilter : Finset.univ.filter (fun j : Fin k => (r j).val < N) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ => (r j).isLt
    simp [hfilter]
  have := partition (embExtras r) N
  omega

theorem retainedIdx_embExtras {N k : Nat} {r : Fin k → Fin N} (hr : StrictMono r) (j : Fin k) :
    retainedIdx (embExtras r) (r j).val = j.val := by
  rw [retainedIdx_eq_card, retained_image r _ (Nat.le_of_lt (r j).isLt),
    Finset.card_image_of_injective _ (fun _ _ h => hr.injective (Fin.ext h))]
  have hfilter : Finset.univ.filter (fun a : Fin k => (r a).val < (r j).val) = Finset.Iio j := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact hr.lt_iff_lt
  rw [hfilter, Fin.card_Iio]

/-- Finite surplus markings and their canonical strictly increasing embeddings. -/
theorem exists_embedding_of_marking {N k : Nat} (f : Nat → Bool) (hk : k ≤ N)
    (hc : extrasBefore f N = N-k) :
    ∃ r : Fin k → Fin N, StrictMono r ∧
      (∀ i < N, embExtras r i = f i) ∧
      (∀ j, retainedIdx f (r j).val = j.val) ∧
      (∀ i : Fin N, f i.val = false ↔ ∃ j, r j = i) := by
  let s := retainedSet f N
  have hcard : s.card = k := by
    have := partition f N
    dsimp [s]
    omega
  let e := s.orderEmbOfFin hcard
  have he (j : Fin k) : e j ∈ s := s.orderEmbOfFin_mem hcard j
  let r : Fin k → Fin N := fun j => ⟨e j, Finset.mem_range.mp (Finset.mem_filter.mp (he j)).1⟩
  have hmono : StrictMono r := fun _ _ h => e.strictMono h
  have covers (i : Fin N) : f i.val = false ↔ ∃ j, r j = i := by
    constructor
    · intro hf
      have his : i.val ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, by simp [hf]⟩
      obtain ⟨j, hj⟩ := (s.orderIsoOfFin hcard).surjective ⟨i.val, his⟩
      exact ⟨j, Fin.ext (by simpa [r,e] using congrArg Subtype.val hj)⟩
    · rintro ⟨j, rfl⟩
      have hne := (Finset.mem_filter.mp (he j)).2
      change f (e j) = false
      cases h : f (e j) <;> simp_all
  have agree (i : Nat) (hi : i < N) : embExtras r i = f i := by
    have hh : embExtras r i = false ↔ f i = false := by
      rw [embExtras_false_iff r hi, covers (⟨i, hi⟩ : Fin N)]
      exact exists_congr fun j => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    cases hx : embExtras r i <;> cases hy : f i <;> simp_all
  refine ⟨r, hmono, agree, ?_, covers⟩
  intro j
  have hpre : extrasBefore (embExtras r) (r j).val = extrasBefore f (r j).val :=
    extrasBefore_congr fun i hi => agree i (Nat.lt_trans hi (r j).isLt)
  simpa only [retainedIdx, hpre] using retainedIdx_embExtras hmono j

end OeisA271648
