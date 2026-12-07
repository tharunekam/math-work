module

public import Mathlib.Combinatorics.Additive.Dissociation

/-! A kernel-checkable search for dissociated subsets with specified integer magnitudes. -/
@[expose] public section
namespace JSP801
open Finset

/-- `excludes xs k mask` prunes a branch whenever two subset sums coincide.
The initial state uses `mask = 1`, the empty subset sum. -/
def excludes : List ℕ → ℕ → ℕ → Bool
  | _, 0, _ => false
  | [], _ + 1, _ => true
  | x :: xs, k + 1, mask =>
    let shift := mask <<< x
    excludes xs (k + 1) mask && ((mask &&& shift != 0) || excludes xs k (mask ||| shift))

private def Represented (B T : Finset ℤ) (m : ℕ) (offset : ℤ) : Prop :=
  ∀ i, m.testBit i = true → ∃ W ⊆ B, Disjoint W T ∧ W.sum id = (i : ℤ) + offset

private lemma abs_injective {B : Finset ℤ} (hB : AddDissociated (B : Set ℤ)) :
    (B : Set ℤ).InjOn Int.natAbs := by
  intro a ha b hb eq
  rcases Int.natAbs_eq_natAbs_iff.mp eq with h | h
  · exact h
  by_contra hab
  have HH : ({a,b} : Finset ℤ) = ∅ := by
    apply hB
    · change ({a,b} : Finset ℤ) ⊆ B
      exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
    · simp
    · change (∑ x ∈ ({a,b} : Finset ℤ), x) = ∑ x ∈ (∅ : Finset ℤ), x
      rw [Finset.sum_insert (by simpa using hab), Finset.sum_singleton, Finset.sum_empty]
      omega
  have := Finset.ext_iff.mp HH a
  simp at this

private lemma add_member {B T W : Finset ℤ} {x : ℤ} (hW : W ⊆ B) (hWT : Disjoint W T)
    (hx : x ∈ T) (hTB : T ⊆ B) :
    insert x W ⊆ B ∧ Disjoint (insert x W) (T.erase x) ∧ x ∉ W := by
  refine ⟨Finset.insert_subset (hTB hx) hW, ?_, fun h ↦ Finset.disjoint_left.mp hWT h hx⟩
  exact Finset.disjoint_left.mpr fun z hz hze ↦ (Finset.mem_insert.mp hz).elim
    (fun eq ↦ (Finset.mem_erase.mp hze).1 eq)
    (fun h ↦ Finset.disjoint_left.mp hWT h (Finset.mem_of_mem_erase hze))

private lemma shift_disjoint {B T : Finset ℤ} {m a : ℕ} {off t : ℤ}
    (hB : AddDissociated (B : Set ℤ)) (hT : T ⊆ B) (ht : t ∈ T) (hta : t.natAbs = a)
    (hm : Represented B T m off) : m &&& (m <<< a) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  suffices ¬ (m.testBit i = true ∧ a ≤ i ∧ m.testBit (i-a) = true) by
    simpa [Bool.and_assoc] using this
  rintro ⟨hi, hai, hj⟩
  obtain ⟨U,hU,hdU,hsU⟩ := hm _ hi
  obtain ⟨V,hV,hdV,hsV⟩ := hm _ hj
  have delta : ((i-a : ℕ) : ℤ) = i - (a : ℤ) := Int.ofNat_sub hai
  have tcase : t = (a : ℤ) ∨ t = -(a : ℤ) := by
    apply Int.natAbs_eq_natAbs_iff.mp
    simpa using hta
  rcases tcase with ep | en
  · obtain ⟨hI,_,htV⟩ := add_member hV hdV ht hT
    have eq : U = insert t V := by
      apply hB (show (U : Set ℤ) ⊆ B from hU) (show ((insert t V : Finset ℤ) : Set ℤ) ⊆ B from hI)
      change U.sum id = (insert t V).sum id
      rw [Finset.sum_insert htV, hsU, hsV, delta]; simp only [id_eq]; omega
    exact Finset.disjoint_left.mp hdU (eq ▸ Finset.mem_insert_self t V) ht
  · obtain ⟨hI,_,htU⟩ := add_member hU hdU ht hT
    have eq : V = insert t U := by
      apply hB (show (V : Set ℤ) ⊆ B from hV) (show ((insert t U : Finset ℤ) : Set ℤ) ⊆ B from hI)
      change V.sum id = (insert t U).sum id
      rw [Finset.sum_insert htU, hsU, hsV, delta]; simp only [id_eq]; omega
    exact Finset.disjoint_left.mp hdV (eq ▸ Finset.mem_insert_self t U) ht

private lemma extend_mask {B T : Finset ℤ} {m a : ℕ} {off t : ℤ}
    (hT : T ⊆ B) (ht : t ∈ T) (hta : t.natAbs = a) (hm : Represented B T m off) :
    ∃ off', Represented B (T.erase t) (m ||| (m <<< a)) off' := by
  have tcase : t = (a : ℤ) ∨ t = -(a : ℤ) := Int.natAbs_eq_natAbs_iff.mp (by simpa using hta)
  rcases tcase with ep | en
  · refine ⟨off, fun i hi ↦ ?_⟩
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hi
    rcases hi with hi | ⟨hai,hi⟩
    · obtain ⟨U,hU,hd,hs⟩ := hm _ hi
      exact ⟨U,hU,hd.mono_right (Finset.erase_subset _ _),hs⟩
    · obtain ⟨V,hV,hd,hs⟩ := hm _ hi
      obtain ⟨hI,hdI,htV⟩ := add_member hV hd ht hT
      refine ⟨insert t V,hI,hdI,?_⟩
      rw [Finset.sum_insert htV, hs, Int.ofNat_sub hai]; simp only [id_eq]; omega
  · refine ⟨off+t, fun i hi ↦ ?_⟩
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hi
    rcases hi with hi | ⟨hai,hi⟩
    · obtain ⟨U,hU,hd,hs⟩ := hm _ hi
      obtain ⟨hI,hdI,htU⟩ := add_member hU hd ht hT
      refine ⟨insert t U,hI,hdI,?_⟩
      rw [Finset.sum_insert htU, hs]; simp only [id_eq]; omega
    · obtain ⟨V,hV,hd,hs⟩ := hm _ hi
      refine ⟨V,hV,hd.mono_right (Finset.erase_subset _ _),?_⟩
      rw [hs,Int.ofNat_sub hai]; omega

private theorem excludes_aux (xs : List ℕ) (B : Finset ℤ) (hB : AddDissociated (B : Set ℤ))
    (T : Finset ℤ) (hT : T ⊆ B) (hx : ∀ t ∈ T, Int.natAbs t ∈ xs)
    (k m : ℕ) (off : ℤ) (hm : Represented B T m off) (hc : excludes xs k m = true) : T.card < k := by
  induction xs generalizing T k m off with
  | nil =>
    have hE : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun t ht ↦ by simpa using hx t ht)
    cases k <;> simp_all [excludes]
  | cons a xs ih =>
    cases k with
    | zero => simp [excludes] at hc
    | succ k =>
      simp only [excludes,Bool.and_eq_true] at hc
      by_cases ht : ∃ t ∈ T, Int.natAbs t = a
      · obtain ⟨t,ht,hta⟩ := ht
        have hdis := shift_disjoint hB hT ht hta hm
        have hc' : excludes xs k (m ||| (m <<< a)) = true := by simpa [hdis] using hc.2
        obtain ⟨off',hm'⟩ := extend_mask hT ht hta hm
        have hrem (z) (hz : z ∈ T.erase t) : Int.natAbs z ∈ xs := by
          obtain ⟨hne,hzT⟩ := Finset.mem_erase.mp hz
          rcases List.mem_cons.mp (hx z hzT) with eq | H
          · exact (hne (abs_injective hB (hT hzT) (hT ht) (eq.trans hta.symm))).elim
          · exact H
        have H := ih (T.erase t) ((Finset.erase_subset _ _).trans hT) hrem k _ off' hm' hc'
        have := Finset.card_erase_add_one ht
        omega
      · apply ih T hT _ _ _ off hm hc.1
        intro t htT
        exact (List.mem_cons.mp (hx t htT)).resolve_left (fun ha ↦ ht ⟨t,htT,ha⟩)

/-- The checker bounds every dissociated integer set with magnitudes from `xs`.
The same check covers all sign choices, including sets containing both signs. -/
theorem excludes_correct (xs : List ℕ) (k : ℕ) (hc : excludes xs k 1 = true)
    (B : Finset ℤ) (hx : ∀ t ∈ B, Int.natAbs t ∈ xs) (hB : AddDissociated (B : Set ℤ)) : B.card < k := by
  apply excludes_aux xs B hB B Finset.Subset.rfl hx k 1 0 _ hc
  intro i hi
  have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hi
  subst i
  exact ⟨∅, by simp, by simp, by simp⟩

end JSP801
