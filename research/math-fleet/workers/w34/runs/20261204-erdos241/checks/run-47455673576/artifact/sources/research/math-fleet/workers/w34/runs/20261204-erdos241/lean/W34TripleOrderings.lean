import W34Energy
import W34PackingFamily

/-!
# Ordered triples for six-term counting

B3 uniqueness bounds an ordinary ordered sum fiber by six permutations. Distinct
orderings of a three-element set also have cardinality six. These are the finite
ingredients for separating proper blocks from repeated-coordinate exceptions.
-/

open scoped BigOperators

namespace W34TripleOrderings

open W34Signed W34Energy W34PackingFamily

abbrev OrderedTriple := (ℕ × ℕ) × ℕ

def permutations (a b c : ℕ) : Finset OrderedTriple :=
  {((a, b), c), ((a, c), b), ((b, a), c),
    ((b, c), a), ((c, a), b), ((c, b), a)}

theorem card_permutations_le (a b c : ℕ) :
    (permutations a b c).card ≤ 6 :=
  Finset.card_le_six

theorem mem_permutations_of_multiset_eq
    {a b c d e f : ℕ}
    (h : (a ::ₘ b ::ₘ c ::ₘ (0 : Multiset ℕ)) =
      (d ::ₘ e ::ₘ f ::ₘ (0 : Multiset ℕ))) :
    ((d, e), f) ∈ permutations a b c := by
  have hd : d = a ∨ d = b ∨ d = c := by
    have hm : d ∈ a ::ₘ b ::ₘ c ::ₘ (0 : Multiset ℕ) := by
      rw [h]
      simp
    simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using hm
  rcases hd with hda | hdb | hdc
  · subst d
    have hp := (Multiset.cons_inj_right a).mp h
    rcases pair_eq_cases hp with ⟨hbe, hcf⟩ | ⟨hbf, hce⟩
    · subst e
      subst f
      simp [permutations]
    · subst f
      subst e
      simp [permutations]
  · subst d
    have hleft :
        (b ::ₘ a ::ₘ c ::ₘ (0 : Multiset ℕ)) =
          (a ::ₘ b ::ₘ c ::ₘ (0 : Multiset ℕ)) :=
      Multiset.cons_swap b a _
    have hp := (Multiset.cons_inj_right b).mp (hleft.trans h)
    rcases pair_eq_cases hp with ⟨hae, hcf⟩ | ⟨haf, hce⟩
    · subst e
      subst f
      simp [permutations]
    · subst f
      subst e
      simp [permutations]
  · subst d
    have hleft :
        (c ::ₘ a ::ₘ b ::ₘ (0 : Multiset ℕ)) =
          (a ::ₘ b ::ₘ c ::ₘ (0 : Multiset ℕ)) := by
      rw [Multiset.cons_swap c a, Multiset.cons_swap c b]
    have hp := (Multiset.cons_inj_right c).mp (hleft.trans h)
    rcases pair_eq_cases hp with ⟨hae, hbf⟩ | ⟨haf, hbe⟩
    · subst e
      subst f
      simp [permutations]
    · subst f
      subst e
      simp [permutations]

def sumTripleFiber (A : Finset ℕ) (x : ℤ) : Finset OrderedTriple :=
  ((A ×ˢ A) ×ˢ A).filter
    (fun p => (p.1.1 : ℤ) + (p.1.2 : ℤ) + (p.2 : ℤ) = x)

theorem mem_sumTripleFiber {A : Finset ℕ} {x : ℤ} {p : OrderedTriple} :
    p ∈ sumTripleFiber A x ↔
      p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A ∧
        (p.1.1 : ℤ) + (p.1.2 : ℤ) + (p.2 : ℤ) = x := by
  simp only [sumTripleFiber, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem sumTripleFiber_subset_permutations
    {A : Finset ℕ} (hB3 : IsB3 A) {x : ℤ} {a b c : ℕ}
    (habc : ((a, b), c) ∈ sumTripleFiber A x) :
    sumTripleFiber A x ⊆ permutations a b c := by
  intro p hp
  rcases p with ⟨⟨d, e⟩, f⟩
  rcases mem_sumTripleFiber.mp habc with ⟨ha, hb, hc, hs⟩
  rcases mem_sumTripleFiber.mp hp with ⟨hd, he, hf, hs'⟩
  dsimp only at hs hs'
  have hsum : a + b + c = d + e + f := by omega
  have hmult :
      (a ::ₘ b ::ₘ c ::ₘ (0 : Multiset ℕ)) =
        (d ::ₘ e ::ₘ f ::ₘ (0 : Multiset ℕ)) := by
    apply hB3
    · simp
    · simp
    · intro z hz
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · intro z hz
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · simpa only [Multiset.sum_cons, Multiset.sum_zero, add_zero, add_assoc] using hsum
  exact mem_permutations_of_multiset_eq hmult

theorem card_sumTripleFiber_le_six
    {A : Finset ℕ} (hB3 : IsB3 A) (x : ℤ) :
    (sumTripleFiber A x).card ≤ 6 := by
  by_cases hzero : (sumTripleFiber A x).card = 0
  · omega
  · obtain ⟨⟨⟨a, b⟩, c⟩, habc⟩ :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hzero)
    exact (Finset.card_le_card (sumTripleFiber_subset_permutations hB3 habc)).trans
      (card_permutations_le a b c)

def distinctOrderings (P : Finset ℕ) : Finset W34MixedTriples.Triple :=
  P.sigma (fun c => (P.erase c).offDiag)

theorem mem_distinctOrderings {P : Finset ℕ} {z : W34MixedTriples.Triple} :
    z ∈ distinctOrderings P ↔
      z.1 ∈ P ∧ z.2.1 ∈ P ∧ z.2.2 ∈ P ∧
        z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2 := by
  simp only [distinctOrderings, Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_erase, ne_comm]
  tauto

theorem card_distinctOrderings {P : Finset ℕ} (hP : P.card = 3) :
    (distinctOrderings P).card = 6 := by
  rw [distinctOrderings, Finset.card_sigma]
  calc
    _ = P.card * 2 := by
      apply Finset.sum_const_nat
      intro c hc
      rw [Finset.offDiag_card, Finset.card_erase_of_mem hc, hP]
    _ = 6 := by rw [hP]

theorem sum_of_distinctOrdering
    {P : Finset ℕ} (hP : P.card = 3) {z : W34MixedTriples.Triple}
    (hz : z ∈ distinctOrderings P) :
    P.sum id = z.1 + z.2.1 + z.2.2 := by
  rcases mem_distinctOrderings.mp hz with ⟨hc, ha, hb, hca, hcb, hab⟩
  have hsub : ({z.1, z.2.1, z.2.2} : Finset ℕ) ⊆ P := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  have hEq : ({z.1, z.2.1, z.2.2} : Finset ℕ) = P :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hP, hca, hcb, hab])
  rw [← hEq]
  simp [hca, hcb, hab, add_assoc]

def assembleSix (z : W34MixedTriples.Triple × W34MixedTriples.Triple) : Six :=
  ⟨(z.1.1, z.2.1), (z.1.2, z.2.2)⟩

def blockOrderings (B : Block) : Finset Six :=
  ((distinctOrderings B.1) ×ˢ (distinctOrderings B.2)).image assembleSix

theorem card_blockOrderings_le {B : Block}
    (hP : B.1.card = 3) (hQ : B.2.card = 3) :
    (blockOrderings B).card ≤ 36 := by
  calc
    _ ≤ ((distinctOrderings B.1) ×ˢ (distinctOrderings B.2)).card :=
      Finset.card_image_le
    _ = 36 := by
      rw [Finset.card_product, card_distinctOrderings hP, card_distinctOrderings hQ]

theorem blockOrderings_subset_sixFiber
    {A : Finset ℕ} {s : ℤ} {B : Block}
    (hB : B ∈ properBlocks A s) :
    blockOrderings B ⊆ sixFiber A s := by
  rcases mem_properBlocks.mp hB with ⟨hPA, hQA, hcP, hcQ, _, hsum⟩
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨⟨z, w⟩, hzw, rfl⟩
  rcases Finset.mem_product.mp hzw with ⟨hz, hw⟩
  have hzSum := sum_of_distinctOrdering hcP hz
  have hwSum := sum_of_distinctOrdering hcQ hw
  dsimp only at hzSum hwSum
  rcases mem_distinctOrderings.mp hz with ⟨hc, ha, hb, _, _, _⟩
  rcases mem_distinctOrderings.mp hw with ⟨hf, hd, he, _, _, _⟩
  apply mem_sixFiber.mpr
  refine ⟨hPA hc, hQA hf, hPA ha, hPA hb, hQA hd, hQA he, ?_⟩
  dsimp only [assembleSix]
  omega

end W34TripleOrderings
