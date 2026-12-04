import Mathlib

namespace OMA.S_mo_489584

/-- `M` is a representation of `n` as a sum of elements of `S`. -/
def IsRep (S : Set ℕ) (n : ℕ) (M : Multiset ℕ) : Prop :=
  (∀ x ∈ M, x ∈ S) ∧ M.sum = n

/-- Every positive integer has an SSR, unique up to permutation. -/
def UniqueSSR (S : Set ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ M : Multiset ℕ, IsRep S n M ∧
    (∀ M' : Multiset ℕ, IsRep S n M' → Multiset.card M ≤ Multiset.card M') ∧
    (∀ M' : Multiset ℕ, IsRep S n M' → Multiset.card M' = Multiset.card M → M' = M)

end OMA.S_mo_489584

namespace OMA.CoinCube489584

open OMA.S_mo_489584

/-- A payment at the given amount with at most the given number of coins. -/
def Low (S : Set ℕ) (q n : ℕ) : Prop :=
  ∃ T : Multiset ℕ, IsRep S n T ∧ T.card ≤ q

private theorem multiset_sum_eq_finset (J : Finset ℕ) : J.val.sum = ∑ s ∈ J, s := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.sum_cons, Finset.sum_insert ha, ih]

/-- Subtract a strictly positive common amount `b`. If every one-label deletion
is still nonnegative and has a payment of length at most `q`, so does the face
itself. A first rise would put every distinct label into one shortest payment. -/
theorem low_negative_face_of_deletions {S : Set ℕ} (hu : UniqueSSR S) (b q : ℕ)
    (hb : 0 < b) (J : Finset ℕ) (hn : J.Nonempty)
    (hcoin : ∀ s ∈ J, s ∈ S) (hp : ∀ s ∈ J, 0 < s)
    (hdel : ∀ s ∈ J, b ≤ ∑ a ∈ J.erase s, a ∧
      Low S q ((∑ a ∈ J.erase s, a) - b)) : Low S q ((∑ a ∈ J, a) - b) := by
  classical
  obtain ⟨s, hs⟩ := hn
  have hbound := (hdel s hs).1
  have hspos := hp s hs
  have he := Finset.sum_erase_add J (fun a : ℕ => a) hs
  obtain ⟨M, hM, hmin, huniq⟩ := hu ((∑ a ∈ J, a) - b) (by omega)
  by_contra hno
  have hlarge : q < M.card := Nat.lt_of_not_ge (fun h => hno ⟨M, hM, h⟩)
  have hsub : J.val ≤ M := (Multiset.le_iff_subset J.nodup).2 (by
    intro a ha
    have haJ : a ∈ J := ha
    obtain ⟨hge, T, hT, hc⟩ := hdel a haJ
    have hers := Finset.sum_erase_add J (fun x : ℕ => x) haJ
    have hrep : IsRep S ((∑ x ∈ J, x) - b) (a ::ₘ T) := by
      constructor
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hxt
        · exact hcoin _ haJ
        · exact hT.1 x hxt
      · rw [Multiset.sum_cons, hT.2]
        omega
    have hle := hmin (a ::ₘ T) hrep
    have hcard : (a ::ₘ T).card = M.card := by
      simp only [Multiset.card_cons] at hle ⊢
      omega
    have heq := huniq (a ::ₘ T) hrep hcard
    exact heq ▸ Multiset.mem_cons_self a T)
  obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.mp hsub
  have htotal := hM.2
  rw [hV, Multiset.sum_add, multiset_sum_eq_finset] at htotal
  omega

/-- In a cube colored by the actual shortest length, if every deletion has
rank at most `q`, the whole face also has rank at most `q`. This gives the
nonincrease between successive homogeneous nonempty levels. -/
theorem negative_face_rank_le {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧
      ∀ T : Multiset ℕ, IsRep S n T → (R n).card ≤ T.card)
    (b q : ℕ) (hb : 0 < b) (J : Finset ℕ) (hn : J.Nonempty)
    (hcoin : ∀ s ∈ J, s ∈ S) (hp : ∀ s ∈ J, 0 < s)
    (hdel : ∀ s ∈ J, b ≤ ∑ a ∈ J.erase s, a ∧
      (R ((∑ a ∈ J.erase s, a) - b)).card ≤ q) :
    (R ((∑ a ∈ J, a) - b)).card ≤ q := by
  obtain ⟨T, hT, hc⟩ := low_negative_face_of_deletions hu b q hb J hn hcoin hp
    (fun s hs => ⟨(hdel s hs).1, R _, (hR _).1, (hdel s hs).2⟩)
  exact ((hR _).2 T hT).trans hc

/-- A common negative offset propagates the singleton rank bound to all
nonempty subsets of distinct denominations. Singleton amount zero is allowed. -/
theorem low_signed_cube_of_low_singletons {S : Set ℕ} (hu : UniqueSSR S)
    (b q : ℕ) (hb : 0 < b) (E : Finset ℕ) (hE : ∀ s ∈ E, s ∈ S)
    (hsingle : ∀ s ∈ E, b ≤ s ∧ Low S q (s - b)) :
    ∀ J ⊆ E, J.Nonempty → Low S q ((∑ s ∈ J, s) - b) := by
  classical
  suffices h : ∀ m : ℕ, ∀ J : Finset ℕ, J.card = m → J ⊆ E → J.Nonempty →
      Low S q ((∑ s ∈ J, s) - b) by
    intro J hJ hn
    exact h J.card J rfl hJ hn
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro J hm hJ hn
    by_cases hone : J.card = 1
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hone
      have hs : s ∈ E := hJ (by simp)
      simpa using (hsingle s hs).2
    · have hpos := Finset.card_pos.mpr hn
      apply low_negative_face_of_deletions hu b q hb J hn (fun s hs => hE s (hJ hs))
        (fun s hs => hb.trans_le (hsingle s (hJ hs)).1)
      intro s hs
      have hcard := Finset.card_erase_of_mem hs
      have hen : (J.erase s).Nonempty := Finset.card_pos.mp (by omega)
      have hsub : J.erase s ⊆ E := (Finset.erase_subset _ _).trans hJ
      obtain ⟨a, ha⟩ := hen
      have haBound := (hsingle a (hsub ha)).1
      have hsum := Finset.sum_erase_add (J.erase s) (fun x : ℕ => x) ha
      refine ⟨by omega, ?_⟩
      exact ih (J.erase s).card (by omega) (J.erase s) rfl hsub ⟨a, ha⟩

private theorem eq_chosen_of_equal_card {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧
      ∀ T : Multiset ℕ, IsRep S n T → (R n).card ≤ T.card)
    {n : ℕ} (hn : 1 ≤ n) {T : Multiset ℕ} (hT : IsRep S n T)
    (hc : T.card = (R n).card) : T = R n := by
  obtain ⟨M, hM, hmin, huniq⟩ := hu n hn
  have heq := Nat.le_antisymm ((hR n).2 M hM) (hmin (R n) (hR n).1)
  exact (huniq T hT (hc.trans heq)).trans (huniq (R n) (hR n).1 heq).symm

/-- A protected singleton already has the full allowed rank. Some other label
can therefore be deleted without lowering the rank of the remaining face. -/
theorem exists_protected_deletion {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsRep S n (R n) ∧
      ∀ T : Multiset ℕ, IsRep S n T → (R n).card ≤ T.card)
    (b q i : ℕ) (hbi : b ≤ i) (J : Finset ℕ) (hi : i ∈ J)
    (hn : (J.erase i).Nonempty) (hcoin : ∀ s ∈ J, s ∈ S)
    (hpos : ∀ s ∈ J, 0 < s) (hanchor : (R (i-b)).card = q)
    (hcap : (R ((∑ a ∈ J, a)-b)).card ≤ q) :
    ∃ s ∈ J.erase i, (R ((∑ a ∈ J, a)-b)).card ≤
      (R ((∑ a ∈ J.erase s, a)-b)).card := by
  classical
  by_contra hno
  have hsub : (J.erase i).val ≤ R ((∑ a ∈ J, a)-b) :=
    (Multiset.le_iff_subset (J.erase i).nodup).2 (by
      intro s hs
      have hsJ : s ∈ J.erase i := hs
      obtain ⟨hne, hsIn⟩ := Finset.mem_erase.mp hsJ
      have hiIn : i ∈ J.erase s := Finset.mem_erase.mpr ⟨Ne.symm hne, hi⟩
      have hlow := Finset.sum_erase_add (J.erase s) (fun a : ℕ => a) hiIn
      have he := Finset.sum_erase_add J (fun a : ℕ => a) hsIn
      have hspos := hpos s hsIn
      let V := R ((∑ a ∈ J.erase s, a)-b)
      have hV := (hR ((∑ a ∈ J.erase s, a)-b)).1
      have hrep : IsRep S ((∑ a ∈ J, a)-b) (s ::ₘ V) := by
        constructor
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hxV
          · exact hcoin _ hsIn
          · exact hV.1 x hxV
        · rw [Multiset.sum_cons]
          change s + (R _).sum = _
          rw [hV.2]
          omega
      have hshort : V.card < (R ((∑ a ∈ J, a)-b)).card :=
        Nat.lt_of_not_ge (fun h => hno ⟨s, hsJ, h⟩)
      have hmin := (hR _).2 (s ::ₘ V) hrep
      have hcard : (s ::ₘ V).card = (R ((∑ a ∈ J, a)-b)).card := by
        simp only [Multiset.card_cons] at hmin ⊢
        omega
      have heq := eq_chosen_of_equal_card hu R hR (by omega) hrep hcard
      exact heq ▸ Multiset.mem_cons_self s V)
  obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.mp hsub
  have hsum := (hR ((∑ a ∈ J, a)-b)).1.2
  rw [hV, Multiset.sum_add, multiset_sum_eq_finset] at hsum
  have he := Finset.sum_erase_add J (fun a : ℕ => a) hi
  have hrep : IsRep S (i-b) V := by
    constructor
    · intro a ha
      apply (hR ((∑ x ∈ J, x)-b)).1.1 a
      rw [hV]
      exact Multiset.mem_add.mpr (Or.inr ha)
    · omega
  have hmin := (hR (i-b)).2 V hrep
  rw [hV, Multiset.card_add] at hcap
  have hlen : 0 < (J.erase i).val.card := Finset.card_pos.mpr hn
  omega

end OMA.CoinCube489584

#check OMA.CoinCube489584.low_negative_face_of_deletions
#print axioms OMA.CoinCube489584.low_negative_face_of_deletions
#check OMA.CoinCube489584.negative_face_rank_le
#print axioms OMA.CoinCube489584.negative_face_rank_le
#check OMA.CoinCube489584.low_signed_cube_of_low_singletons
#print axioms OMA.CoinCube489584.low_signed_cube_of_low_singletons
#check OMA.CoinCube489584.exists_protected_deletion
#print axioms OMA.CoinCube489584.exists_protected_deletion
