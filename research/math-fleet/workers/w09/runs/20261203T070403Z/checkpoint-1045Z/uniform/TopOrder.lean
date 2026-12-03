import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite upper-set comparisons for signed weight grids in MO 121687. -/

namespace MO121687.TopOrder

open scoped BigOperators

variable {α β 𝕜 : Type*} [Preorder α] [Preorder β]
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Being an upper set is understood relative to a finite support. -/
def UpperIn (s t : Finset α) : Prop :=
  ∀ ⦃i j⦄, i ∈ t → j ∈ s → i ≤ j → j ∈ t

/-- Every relative upper set has nonnegative signed mass. -/
def UpperMass {R : Type*} [AddCommMonoid R] [Preorder R] (s : Finset α) (w : α → R) : Prop :=
  ∀ t ⊆ s, UpperIn s t → 0 ≤ ∑ i ∈ t, w i

/-- Remove the lowest level of a nonnegative increasing test to pass from upper
set indicators to every nonnegative increasing test. -/
theorem weighted_sum_nonneg {s : Finset α} {w f : α → 𝕜}
    (hw : UpperMass s w) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hmono : MonotoneOn f (s : Set α)) : 0 ≤ ∑ i ∈ s, f i * w i := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a, ha, hmin⟩ := s.exists_min_image f hs
      let t := s.filter (fun i => f a < f i)
      have hts : t ⊆ s := Finset.filter_subset _ _
      have hlt : t ⊂ s := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hts, ?_⟩
        intro heq
        have hat : a ∈ t := heq.symm ▸ ha
        simp [t] at hat
      have hut : UpperIn s t := by
        intro i j hi hj hij
        obtain ⟨his, hfi⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨hj, hfi.trans_le (hmono his hj hij)⟩
      have hwt : UpperMass t w := by
        intro u hu huu
        apply hw u (hu.trans hts)
        intro i j hi hj hij
        exact huu hi (hut (hu hi) hj hij) hij
      have hsmall := ih t hlt hwt
        (f := fun i => f i - f a)
        (fun i hit => sub_nonneg.mpr (hmin i (hts hit)))
        (fun i hi j hj hij => sub_le_sub_right (hmono (hts hi) (hts hj) hij) _)
      have htotal : 0 ≤ ∑ i ∈ s, w i := hw s (by rfl) (by intro i j hi hj hij; exact hj)
      have hsame : (∑ i ∈ t, (f i - f a) * w i) =
          ∑ i ∈ s, (f i - f a) * w i := by
        apply Finset.sum_subset hts
        intro i his hit
        have heq : f i = f a := by
          apply le_antisymm _ (hmin i his)
          exact le_of_not_gt (fun h => hit (Finset.mem_filter.mpr ⟨his, h⟩))
        rw [heq, sub_self, zero_mul]
      rw [hsame] at hsmall
      calc
        0 ≤ (∑ i ∈ s, (f i - f a) * w i) + f a * ∑ i ∈ s, w i :=
          add_nonneg hsmall (mul_nonneg (hf a ha) htotal)
        _ = ∑ i ∈ s, f i * w i := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i hi
          ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

omit [IsStrictOrderedRing 𝕜] in
/-- Restriction to an upper subset preserves the comparison. -/
theorem upperMass_restrict {s u : Finset α} {w : α → 𝕜}
    (hw : UpperMass s w) (hus : u ⊆ s) (hu : UpperIn s u) : UpperMass u w := by
  intro t htu ht
  apply hw t (htu.trans hus)
  intro i j hi hj hij
  exact ht hi (hu (htu hi) hj hij) hij

/-- An increasing likelihood multiplier transfers all upper-set inequalities. -/
theorem upperMass_mul {s : Finset α} {w r : α → 𝕜}
    (hw : UpperMass s w) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hm : MonotoneOn r (s : Set α)) : UpperMass s (fun i => r i * w i) := by
  intro t hts ht
  exact weighted_sum_nonneg (upperMass_restrict hw hts ht)
    (fun i hi => hr i (hts hi)) (fun i hi j hj hij => hm (hts hi) (hts hj) hij)

/-- Signed-mass comparison in the usual two-measure form. -/
theorem test_sum_le {s : Finset α} {a b f : α → 𝕜}
    (hw : UpperMass s (fun i => b i - a i)) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hm : MonotoneOn f (s : Set α)) :
    ∑ i ∈ s, f i * a i ≤ ∑ i ∈ s, f i * b i := by
  have h := weighted_sum_nonneg hw hf hm
  simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] using h

/-- Lift independent one-dimensional upper-set comparisons to any increasing
nonnegative test on their product. The total masses need not be normalized. -/
theorem product_test_sum_le {s : Finset α} {t : Finset β}
    {a b : α → 𝕜} {c d : β → 𝕜} {f : α → β → 𝕜}
    (hab : UpperMass s (fun i => b i - a i))
    (hcd : UpperMass t (fun j => d j - c j))
    (ha : ∀ i ∈ s, 0 ≤ a i) (hd : ∀ j ∈ t, 0 ≤ d j)
    (hf : ∀ i ∈ s, ∀ j ∈ t, 0 ≤ f i j)
    (hmx : ∀ j ∈ t, MonotoneOn (fun i => f i j) (s : Set α))
    (hmy : ∀ i ∈ s, MonotoneOn (f i) (t : Set β)) :
    ∑ i ∈ s, (∑ j ∈ t, f i j * c j) * a i ≤
      ∑ i ∈ s, (∑ j ∈ t, f i j * d j) * b i := by
  calc
    _ ≤ ∑ i ∈ s, (∑ j ∈ t, f i j * d j) * a i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (test_sum_le hcd (hf i hi) (hmy i hi)) (ha i hi)
    _ ≤ _ := by
      apply test_sum_le hab
      · intro i hi
        exact Finset.sum_nonneg (fun j hj => mul_nonneg (hf i hi j hj) (hd j hj))
      · intro i hi k hk hik
        exact Finset.sum_le_sum (fun j hj =>
          mul_le_mul_of_nonneg_right (hmx j hj hi hk hik) (hd j hj))

omit [IsStrictOrderedRing 𝕜] in
/-- On a finite chain, testing each tail suffices for every upper set. -/
theorem upperMass_of_tail_sums {ι : Type*} [LinearOrder ι] {s : Finset ι} {w : ι → 𝕜}
    (h : ∀ i ∈ s, 0 ≤ ∑ j ∈ s.filter (fun j => i ≤ j), w j) : UpperMass s w := by
  classical
  intro t hts ht
  by_cases hne : t.Nonempty
  · let i := t.min' hne
    have hi : i ∈ t := Finset.min'_mem _ _
    have heq : t = s.filter (fun j => i ≤ j) := by
      ext j
      constructor
      · intro hj
        exact Finset.mem_filter.mpr ⟨hts hj, t.min'_le j hj⟩
      · intro hj
        obtain ⟨hjs, hij⟩ := Finset.mem_filter.mp hj
        exact ht hi hjs hij
    rw [heq]
    exact h i (hts hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- A relative upper-set indicator is a nonnegative increasing test. -/
theorem upperMass_iff_tests {s : Finset α} {w : α → 𝕜} :
    UpperMass s w ↔ ∀ f : α → 𝕜, (∀ i ∈ s, 0 ≤ f i) → MonotoneOn f (s : Set α) →
      0 ≤ ∑ i ∈ s, f i * w i := by
  classical
  refine ⟨fun hw f hf hm => weighted_sum_nonneg hw hf hm, ?_⟩
  intro h t hts ht
  let f : α → 𝕜 := fun i => if i ∈ t then 1 else 0
  have hmono : MonotoneOn f (s : Set α) := by
    intro i hi j hj hij
    by_cases hit : i ∈ t
    · simp [f, hit, ht hit hj hij]
    · by_cases hjt : j ∈ t <;> simp [f, hit, hjt]
  have hsum := h f (by intro i hi; by_cases ht' : i ∈ t <;> simp [f, ht']) hmono
  have heq : s.filter (· ∈ t) = t := by ext i; simp [and_iff_right_of_imp (@hts i)]
  rw [← heq, Finset.sum_filter]
  simpa [f, ite_mul] using hsum

/-- Product upper set comparison for independent positive marginals. -/
theorem upperMass_product {s : Finset α} {t : Finset β}
    {a b : α → 𝕜} {c d : β → 𝕜}
    (hab : UpperMass s (fun i => b i - a i))
    (hcd : UpperMass t (fun j => d j - c j))
    (ha : ∀ i ∈ s, 0 ≤ a i) (hd : ∀ j ∈ t, 0 ≤ d j) :
    UpperMass (s ×ˢ t) (fun z => b z.1 * d z.2 - a z.1 * c z.2) := by
  rw [upperMass_iff_tests]
  intro f hf hm
  have hp := product_test_sum_le (f := fun i j => f (i,j)) hab hcd ha hd
    (by intro i hi j hj; exact hf _ (Finset.mem_product.mpr ⟨hi, hj⟩))
    (by
      intro j hj i hi k hk hik
      exact hm (Finset.mem_product.mpr ⟨hi,hj⟩) (Finset.mem_product.mpr ⟨hk,hj⟩) ⟨hik,le_rfl⟩)
    (by
      intro i hi j hj k hk hjk
      exact hm (Finset.mem_product.mpr ⟨hi,hj⟩) (Finset.mem_product.mpr ⟨hi,hk⟩) ⟨le_rfl,hjk⟩)
  simp_rw [Finset.sum_mul] at hp
  rw [Finset.sum_product]
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_nonneg]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hp

/-- A product reference can be reweighted separately in each axis. The target
marginals may vanish on lower tails, while reference marginals must be positive
on the listed finite supports. -/
theorem upperMass_product_reweight {s : Finset α} {t : Finset β}
    {u U : α → 𝕜} {v V : β → 𝕜} {w : α × β → 𝕜}
    (hu : ∀ i ∈ s, 0 < u i) (hv : ∀ j ∈ t, 0 < v j)
    (hU : ∀ i ∈ s, 0 ≤ U i) (hV : ∀ j ∈ t, 0 ≤ V j)
    (hxu : MonotoneOn (fun i => U i / u i) (s : Set α))
    (hxv : MonotoneOn (fun j => V j / v j) (t : Set β))
    (hw : UpperMass (s ×ˢ t) (fun z => u z.1 * v z.2 * w z)) :
    UpperMass (s ×ˢ t) (fun z => U z.1 * V z.2 * w z) := by
  let r : α × β → 𝕜 := fun z => (U z.1 / u z.1) * (V z.2 / v z.2)
  have hr {z} (hz : z ∈ s ×ˢ t) : 0 ≤ r z :=
    mul_nonneg (div_nonneg (hU _ (Finset.mem_product.mp hz).1) (hu _ (Finset.mem_product.mp hz).1).le)
      (div_nonneg (hV _ (Finset.mem_product.mp hz).2) (hv _ (Finset.mem_product.mp hz).2).le)
  have hm : MonotoneOn r (↑(s ×ˢ t) : Set (α × β)) := by
    intro z hz zz hzz hle
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hz
    obtain ⟨hi',hj'⟩ := Finset.mem_product.mp hzz
    exact mul_le_mul (hxu hi hi' hle.1) (hxv hj hj' hle.2)
      (div_nonneg (hV _ hj) (hv _ hj).le) (div_nonneg (hU _ hi') (hu _ hi').le)
  have h := upperMass_mul hw (fun z hz => hr hz) hm
  intro q hq hh
  refine (h q hq hh).trans_eq (Finset.sum_congr rfl ?_)
  intro z hz
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp (hq hz)
  dsimp [r]
  field_simp [(hu _ hi).ne', (hv _ hj).ne']

/-- Adjacent cross products suffice for monotone likelihood ratios even when
the target weights have initial zeros. -/
theorem monotoneOn_ratio_Icc {lo hi : ℕ} {u U : ℕ → 𝕜}
    (hu : ∀ i ∈ Set.Icc lo hi, 0 < u i)
    (h : ∀ i, lo ≤ i → i < hi → U i * u (i+1) ≤ U (i+1) * u i) :
    MonotoneOn (fun i => U i / u i) (Set.Icc lo hi) := by
  intro i hi' j hj hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hj' : j ∈ Set.Icc lo hi := ⟨hi'.1.trans hij,Nat.le_of_succ_le hj.2⟩
    exact (ih hj').trans ((div_le_div_iff₀ (hu j hj') (hu _ hj)).mpr (h j hj'.1 hj.2))

/-- Deleting zero-mass points preserves an upper-set comparison, even if the
remaining support is not itself an upper set. -/
theorem upperMass_support {R : Type*} [AddCommMonoid R] [Preorder R] {s t : Finset α}
    {w : α → R} (h : UpperMass s w) (ht : t ⊆ s)
    (hz : ∀ i ∈ s, i ∉ t → w i = 0) : UpperMass t w := by
  classical
  intro q hq hh
  let v := s.filter fun j => ∃ i ∈ q, i ≤ j
  have hvs : v ⊆ s := Finset.filter_subset _ _
  have hqv : q ⊆ v := fun i hi => Finset.mem_filter.mpr ⟨ht (hq hi),i,hi,le_rfl⟩
  have hv : UpperIn s v := by
    intro i j hi hj hij
    obtain ⟨k,hk,hki⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨hj,k,hk,hki.trans hij⟩
  have heq : ∑ i ∈ q, w i = ∑ i ∈ v, w i := by
    apply Finset.sum_subset hqv
    intro i hi hni
    apply hz i (hvs hi)
    intro hit
    obtain ⟨k,hk,hki⟩ := (Finset.mem_filter.mp hi).2
    exact hni (hh hk hit hki)
  rw [heq]
  exact h v hvs hv

/-- Extending a verified core grid by nonnegative masses is valid even when
the new points have no likelihood ratio against the reference core. -/
theorem upperMass_nonneg_extension {s t : Finset α} {w : α → 𝕜}
    (h : UpperMass t w) (ht : t ⊆ s) (hz : ∀ i ∈ s, i ∉ t → 0 ≤ w i) :
    UpperMass s w := by
  classical
  intro q hq hh
  have hqt : UpperIn t (q ∩ t) := by
    intro i j hi hj hij
    exact Finset.mem_inter.mpr ⟨hh (Finset.mem_inter.mp hi).1 (ht hj) hij,hj⟩
  refine (h (q ∩ t) Finset.inter_subset_right hqt).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
  intro i hi hin
  apply hz i (hq hi)
  exact fun hit => hin (Finset.mem_inter.mpr ⟨hi,hit⟩)

end MO121687.TopOrder
