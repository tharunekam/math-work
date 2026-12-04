import Mathlib

namespace OMA.CoinPermutation489584

theorem exists_word_of_length (L : List ℕ) (H : ℕ) (hL : L.length = H) :
    ∃ w : Fin H → ℕ, List.ofFn w = L := by
  let w : Fin H → ℕ := fun i => L.get (Fin.cast hL.symm i)
  refine ⟨w, ?_⟩
  calc
    List.ofFn w = List.ofFn L.get := (List.ofFn_congr hL L.get).symm
    _ = L := List.ofFn_get L

/-- Injectively encoded orderings of one multiset number at most its factorial. -/
theorem card_le_factorial_of_permutations {α : Type*} [DecidableEq α]
    (F : Finset α) (encode : α → List ℕ) (hinj : Function.Injective encode)
    (L : List ℕ) (hperm : ∀ w ∈ F, (encode w).Perm L) :
    F.card ≤ L.length.factorial := by
  classical
  have hsub : F.image encode ⊆ L.permutations.toFinset := by
    intro U hU
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm w hw))
  calc
    F.card = (F.image encode).card := (Finset.card_image_of_injective F hinj).symm
    _ ≤ L.permutations.toFinset.card := Finset.card_le_card hsub
    _ ≤ L.permutations.length := List.toFinset_card_le L.permutations
    _ = L.length.factorial := List.length_permutations L

/-- Every distinct ordering occurs when a tuple family is exactly one
permutation fiber of a list without repeated entries. -/
theorem card_words_of_nodup {H : ℕ} (F : Finset (Fin H → ℕ))
    (L : List ℕ) (hlen : L.length = H) (hnd : L.Nodup)
    (hF : ∀ w, w ∈ F ↔ (List.ofFn w).Perm L) :
    F.card = H.factorial := by
  classical
  have heq : F.image List.ofFn = L.permutations.toFinset := by
    ext U
    constructor
    · intro hU
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr ((hF w).mp hw))
    · intro hU
      have hp := List.mem_permutations.mp (List.mem_toFinset.mp hU)
      obtain ⟨w, hw⟩ := exists_word_of_length U H (hp.length_eq.trans hlen)
      exact Finset.mem_image.mpr ⟨w, (hF w).mpr (by simpa only [hw] using hp), hw⟩
  calc
    F.card = (F.image List.ofFn).card :=
      (Finset.card_image_of_injective F List.ofFn_injective).symm
    _ = L.permutations.toFinset.card := congrArg Finset.card heq
    _ = L.permutations.length := List.toFinset_card_of_nodup (List.nodup_permutations L hnd)
    _ = H.factorial := by rw [List.length_permutations, hlen]

theorem card_eq_factorial_of_permutations {α : Type*} [DecidableEq α]
    (F : Finset α) (encode : α → List ℕ) (hinj : Function.Injective encode)
    (L : List ℕ) (hnd : L.Nodup)
    (hperm : ∀ w ∈ F, (encode w).Perm L)
    (hcover : ∀ U : List ℕ, U.Perm L → ∃ w ∈ F, encode w = U) :
    F.card = L.length.factorial := by
  classical
  have heq : F.image encode = L.permutations.toFinset := by
    ext U
    constructor
    · intro hU
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU
      exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm w hw))
    · intro hU
      obtain ⟨w, hw, he⟩ := hcover U (List.mem_permutations.mp (List.mem_toFinset.mp hU))
      exact Finset.mem_image.mpr ⟨w, hw, he⟩
  calc
    F.card = (F.image encode).card := (Finset.card_image_of_injective F hinj).symm
    _ = L.permutations.toFinset.card := congrArg Finset.card heq
    _ = L.permutations.length := List.toFinset_card_of_nodup (List.nodup_permutations L hnd)
    _ = L.length.factorial := List.length_permutations L

theorem scaled_ofFn_injective {H p : ℕ} (hp : 0 < p) :
    Function.Injective (fun w : Fin H → ℕ => List.ofFn (fun i => p * w i)) := by
  intro w v he
  have hf := List.ofFn_injective he
  funext i
  have hi := congrFun hf i
  exact (Nat.le_of_mul_le_mul_left hi.le hp).antisymm
    (Nat.le_of_mul_le_mul_left hi.ge hp)

theorem map_mul_div_eq (p : ℕ) (L : List ℕ) (hdiv : ∀ s ∈ L, p ∣ s) :
    (L.map (fun s => s / p)).map (fun s => p*s) = L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : p * (a / p) = a := Nat.mul_div_cancel' (hdiv a (by simp))
    have htail : ∀ s ∈ L, p ∣ s := fun s hs => hdiv s (by simp [hs])
    simp only [List.map_cons, ha, ih htail]

theorem word_sum_fiber_total {α : Type*} [DecidableEq α] (F : Finset α)
    (value : α → ℕ) (X : ℕ) (hbound : ∀ w ∈ F, value w ≤ X) :
    ∑ n ∈ Finset.range (X+1), (F.filter (fun w => value w = n)).card = F.card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    (∑ w ∈ F, ∑ n ∈ Finset.range (X+1), if value w = n then 1 else 0) =
        ∑ _w ∈ F, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro w hw
      simp [hbound w hw, Nat.lt_succ_iff]
    _ = F.card := by simp

end OMA.CoinPermutation489584

#print axioms OMA.CoinPermutation489584.exists_word_of_length
#print axioms OMA.CoinPermutation489584.card_le_factorial_of_permutations
#print axioms OMA.CoinPermutation489584.card_words_of_nodup
#print axioms OMA.CoinPermutation489584.card_eq_factorial_of_permutations
#print axioms OMA.CoinPermutation489584.scaled_ofFn_injective
#print axioms OMA.CoinPermutation489584.map_mul_div_eq
#print axioms OMA.CoinPermutation489584.word_sum_fiber_total
