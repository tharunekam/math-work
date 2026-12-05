import Mathlib

/-!
# Signed triple fibers for B3 subsets of an abelian group

The ambient group may have torsion and need not be finite.  The B3 condition
uses all three-element multisets, including repeated summands.  The spatial
fiber identity is independent of the odd-order Fourier arguments.
-/

namespace W34GroupSigned

variable {G : Type*}

/-- The exact cardinality-three uniqueness condition used in Erdos241.f. -/
def IsB3 [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ m₁ m₂ : Multiset G,
    m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) →
    (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

/-- A signed triple whose negative entry differs from both positive entries
has a unique negative entry and unique unordered positive pair. Repetitions
within the positive pair are allowed. -/
theorem signedTriple_unique [AddCommGroup G]
    {A : Finset G} (hB3 : IsB3 A)
    {a b c d e f : G}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A)
    (hsum : a + b + f = d + e + c)
    (hca : c ≠ a) (hcb : c ≠ b) :
    c = f ∧
      (a ::ₘ b ::ₘ (0 : Multiset G)) =
        (d ::ₘ e ::ₘ (0 : Multiset G)) := by
  have htrip :
      (f ::ₘ a ::ₘ b ::ₘ (0 : Multiset G)) =
        (c ::ₘ d ::ₘ e ::ₘ (0 : Multiset G)) := by
    apply hB3
    · simp
    · simp
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simpa [add_assoc, add_comm, add_left_comm] using hsum
  have hcmem : c ∈ f ::ₘ a ::ₘ b ::ₘ (0 : Multiset G) := by
    rw [htrip]
    simp
  have hcf : c = f := by
    simpa [hca, hcb] using hcmem
  refine ⟨hcf, ?_⟩
  rw [← hcf] at htrip
  exact (Multiset.cons_inj_right c).mp htrip

/-- Equality of unordered pairs has exactly the two usual ordered forms. -/
theorem pair_eq_cases
    {a b d e : G}
    (hpair :
      (a ::ₘ b ::ₘ (0 : Multiset G)) =
        (d ::ₘ e ::ₘ (0 : Multiset G))) :
    (a = d ∧ b = e) ∨ (a = e ∧ b = d) := by
  have hamem : a ∈ d ::ₘ e ::ₘ (0 : Multiset G) := by
    rw [← hpair]
    simp
  have ha : a = d ∨ a = e := by
    simpa using hamem
  rcases ha with had | hae
  · left
    refine ⟨had, ?_⟩
    rw [had] at hpair
    have hs :
        (b ::ₘ (0 : Multiset G)) = (e ::ₘ (0 : Multiset G)) :=
      (Multiset.cons_inj_right d).mp hpair
    exact (Multiset.cons_inj_left (0 : Multiset G)).mp hs
  · right
    refine ⟨hae, ?_⟩
    rw [hae] at hpair
    rw [Multiset.cons_swap d e (0 : Multiset G)] at hpair
    have hs :
        (b ::ₘ (0 : Multiset G)) = (d ::ₘ (0 : Multiset G)) :=
      (Multiset.cons_inj_right e).mp hpair
    exact (Multiset.cons_inj_left (0 : Multiset G)).mp hs

variable [AddCommGroup G] [DecidableEq G]

abbrev Triple (G : Type*) := (G × G) × G

def signedValue (p : Triple G) : G := p.1.1 + p.1.2 - p.2

def tripleFiber (A : Finset G) (x : G) : Finset (Triple G) :=
  ((A ×ˢ A) ×ˢ A).filter (fun p => signedValue p = x)

def signedSupport (A : Finset G) : Finset G :=
  ((A ×ˢ A) ×ˢ A).image signedValue

def doubledImage (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun p : G × G => p.1 + p.1 - p.2)

def indicator (S : Finset G) (x : G) : ℤ := if x ∈ S then 1 else 0

theorem mem_tripleFiber {A : Finset G} {x : G} {p : Triple G} :
    p ∈ tripleFiber A x ↔
      p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A ∧ p.1.1 + p.1.2 - p.2 = x := by
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hpA, hval⟩
    rcases Finset.mem_product.mp hpA with ⟨hab, hc⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    exact ⟨ha, hb, hc, hval⟩
  · rintro ⟨ha, hb, hc, hval⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hc⟩, hval⟩

theorem mem_signedSupport {A : Finset G} {x : G} :
    x ∈ signedSupport A ↔ ∃ p, p ∈ tripleFiber A x := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, hx⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hx⟩⟩
  · rintro ⟨p, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hpA, hpX⟩
    exact Finset.mem_image.mpr ⟨p, hpA, hpX⟩

theorem mem_doubledImage {A : Finset G} {x : G} :
    x ∈ doubledImage A ↔ ∃ a ∈ A, ∃ c ∈ A, a + a - c = x := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨⟨a, c⟩, hp, hval⟩
    rcases Finset.mem_product.mp hp with ⟨ha, hc⟩
    exact ⟨a, ha, c, hc, hval⟩
  · rintro ⟨a, ha, c, hc, hval⟩
    exact Finset.mem_image.mpr ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩, hval⟩

theorem doubledImage_subset (A : Finset G) : doubledImage A ⊆ signedSupport A := by
  intro x hx
  rcases mem_doubledImage.mp hx with ⟨a, ha, c, hc, hval⟩
  exact mem_signedSupport.mpr ⟨((a, a), c), mem_tripleFiber.mpr ⟨ha, ha, hc, hval⟩⟩

theorem subset_doubledImage (A : Finset G) : A ⊆ doubledImage A := by
  intro x hx
  exact mem_doubledImage.mpr ⟨x, hx, x, hx, by abel⟩

/-- Outside A the ordered fiber consists of one positive pair and its swap. -/
theorem tripleFiber_eq_swaps
    {A : Finset G} (hB3 : IsB3 A) {x a b c : G}
    (hx : x ∉ A) (hp : ((a, b), c) ∈ tripleFiber A x) :
    tripleFiber A x = {((a, b), c), ((b, a), c)} := by
  rcases mem_tripleFiber.mp hp with ⟨ha, hb, hc, hval⟩
  change a + b - c = x at hval
  have hca : c ≠ a := by
    intro heq
    have hbx : b = x := by
      rw [← hval, heq]
      abel
    exact hx (hbx ▸ hb)
  have hcb : c ≠ b := by
    intro heq
    have hax : a = x := by
      rw [← hval, heq]
      abel
    exact hx (hax ▸ ha)
  ext p
  constructor
  · intro h
    rcases p with ⟨⟨d, e⟩, f⟩
    rcases mem_tripleFiber.mp h with ⟨hd, he, hf, hval'⟩
    change d + e - f = x at hval'
    have hsum : a + b + f = d + e + c := by
      calc
        _ = (a + b - c) + (c + f) := by abel
        _ = (d + e - f) + (c + f) := by rw [hval, hval']
        _ = _ := by abel
    obtain ⟨hcf, hpair⟩ := signedTriple_unique hB3 ha hb hc hd he hf hsum hca hcb
    rcases pair_eq_cases hpair with ⟨had, hbe⟩ | ⟨hae, hbd⟩
    · exact Finset.mem_insert.mpr (Or.inl
        (Prod.ext (Prod.ext had.symm hbe.symm) hcf.symm))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (Prod.ext (Prod.ext hbd.symm hae.symm) hcf.symm)))
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]
      exact hp
    · rw [Finset.mem_singleton.mp h]
      apply mem_tripleFiber.mpr
      exact ⟨hb, ha, hc, by simpa only [add_comm b a] using hval⟩

omit [DecidableEq G] in
/-- Pair-sum uniqueness follows by padding with any member of A. -/
theorem pair_sum_unique
    {A : Finset G} (hB3 : IsB3 A) {a b c x : G}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hx : x ∈ A)
    (hsum : a + b = c + x) :
    (a = c ∧ b = x) ∨ (a = x ∧ b = c) := by
  have hTrip :
      (x ::ₘ a ::ₘ b ::ₘ (0 : Multiset G)) =
        (x ::ₘ c ::ₘ x ::ₘ (0 : Multiset G)) := by
    apply hB3
    · simp
    · simp
    · intro y hy
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    · intro y hy
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    · simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
      rw [hsum]
  exact pair_eq_cases ((Multiset.cons_inj_right x).mp hTrip)

/-- The two cancellation families intersect only at the all-x triple; the
second copy is removed before counting. -/
theorem tripleFiber_eq_cancellations
    {A : Finset G} (hB3 : IsB3 A) {x : G} (hx : x ∈ A) :
    tripleFiber A x =
      A.image (fun a => ((x, a), a)) ∪
        (A.erase x).image (fun a => ((a, x), a)) := by
  ext p
  constructor
  · intro hp
    rcases p with ⟨⟨a, b⟩, c⟩
    rcases mem_tripleFiber.mp hp with ⟨ha, hb, hc, hval⟩
    change a + b - c = x at hval
    have hsum : a + b = c + x := by
      calc
        _ = c + (a + b - c) := by abel
        _ = _ := by rw [hval]
    rcases pair_sum_unique hB3 ha hb hc hx hsum with ⟨hac, hbx⟩ | ⟨hax, hbc⟩
    · by_cases hcx : c = x
      · apply Finset.mem_union.mpr
        left
        exact Finset.mem_image.mpr
          ⟨c, hc, Prod.ext (Prod.ext (hcx.symm.trans hac.symm)
            (hcx.trans hbx.symm)) rfl⟩
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨c, Finset.mem_erase.mpr ⟨hcx, hc⟩, Prod.ext (Prod.ext hac.symm hbx.symm) rfl⟩))
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨c, hc, Prod.ext (Prod.ext hax.symm hbc.symm) rfl⟩))
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      exact mem_tripleFiber.mpr ⟨hx, ha, ha, by dsimp only; abel⟩
    · rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      have haA := (Finset.mem_erase.mp ha).2
      exact mem_tripleFiber.mpr ⟨haA, hx, haA, by dsimp only; abel⟩

theorem card_tripleFiber_of_mem
    {A : Finset G} (hB3 : IsB3 A) {x : G} (hx : x ∈ A) :
    (tripleFiber A x).card + 1 = 2 * A.card := by
  have hDisj : Disjoint (A.image (fun a => ((x, a), a)))
      ((A.erase x).image (fun a => ((a, x), a))) := by
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    rcases Finset.mem_image.mp h₁ with ⟨a, ha, h₁⟩
    rcases Finset.mem_image.mp h₂ with ⟨b, hb, h₂⟩
    have hEq := congrArg (fun z : Triple G => z.1.1) (h₂.trans h₁.symm)
    exact (Finset.mem_erase.mp hb).1 hEq
  have hLeft : Function.Injective (fun a : G => ((x, a), a)) :=
    fun _ _ h => congrArg Prod.snd h
  have hRight : Function.Injective (fun a : G => ((a, x), a)) :=
    fun _ _ h => congrArg Prod.snd h
  rw [tripleFiber_eq_cancellations hB3 hx, Finset.card_union_of_disjoint hDisj,
    Finset.card_image_of_injective _ hLeft, Finset.card_image_of_injective _ hRight]
  have hErase := Finset.card_erase_add_one hx
  omega

/-- Exact integer-valued spatial identity, valid for every finite B3 subset of
an additive commutative group and every label, including all degenerate cases. -/
theorem signed_fiber_indicator_identity
    {A : Finset G} (hB3 : IsB3 A) (x : G) :
    ((tripleFiber A x).card : ℤ) =
      2 * indicator (signedSupport A) x - indicator (doubledImage A) x +
        (2 * (A.card : ℤ) - 2) * indicator A x := by
  by_cases hx : x ∈ A
  · have hJ := subset_doubledImage A hx
    have hS := doubledImage_subset A hJ
    have hc := card_tripleFiber_of_mem hB3 hx
    simp only [indicator, if_pos hx, if_pos hJ, if_pos hS, mul_one]
    omega
  · by_cases hJ : x ∈ doubledImage A
    · have hS := doubledImage_subset A hJ
      rcases mem_doubledImage.mp hJ with ⟨a, ha, c, hc, hval⟩
      have hp : ((a, a), c) ∈ tripleFiber A x :=
        mem_tripleFiber.mpr ⟨ha, ha, hc, hval⟩
      rw [tripleFiber_eq_swaps hB3 hx hp]
      simp [indicator, hx, hJ, hS]
    · by_cases hS : x ∈ signedSupport A
      · rcases mem_signedSupport.mp hS with ⟨⟨⟨a, b⟩, c⟩, hp⟩
        rcases mem_tripleFiber.mp hp with ⟨ha, hb, hc, hval⟩
        have hab : a ≠ b := by
          intro h
          apply hJ
          apply mem_doubledImage.mpr
          subst b
          exact ⟨a, ha, c, hc, hval⟩
        have hne : ((a, b), c) ≠ ((b, a), c) := by
          intro h
          exact hab (congrArg (fun z : Triple G => z.1.1) h)
        rw [tripleFiber_eq_swaps hB3 hx hp]
        simp [indicator, hx, hJ, hS, hne]
      · have hEmpty : tripleFiber A x = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          exact hS (mem_signedSupport.mpr ⟨p, hp⟩)
        simp [hEmpty, indicator, hx, hJ, hS]

/-- A repeated positive label has multiplicity at least two and is therefore
determined even when the third entry coincides with it. -/
theorem doubled_sum_eq_coordinates
    {A : Finset G} (hB3 : IsB3 A) {a b d e : G}
    (ha : a ∈ A) (hb : b ∈ A) (hd : d ∈ A) (he : e ∈ A)
    (hs : a + a + b = d + d + e) : a = d ∧ b = e := by
  have hm : (a ::ₘ a ::ₘ b ::ₘ (0 : Multiset G)) =
      (d ::ₘ d ::ₘ e ::ₘ (0 : Multiset G)) := by
    apply hB3
    · simp
    · simp
    · intro y hy
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    · intro y hy
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    · simpa only [Multiset.sum_cons, Multiset.sum_zero, add_zero, add_assoc] using hs
  have had : a = d := by
    by_contra h
    have haMem : a ∈ d ::ₘ d ::ₘ e ::ₘ (0 : Multiset G) := by
      rw [← hm]
      simp
    have hae : a = e := by simpa [h] using haMem
    rw [← hae] at hm
    have hSwap : (a ::ₘ d ::ₘ d ::ₘ (0 : Multiset G)) =
        (d ::ₘ d ::ₘ a ::ₘ (0 : Multiset G)) := by
      calc
        _ = (d ::ₘ a ::ₘ d ::ₘ (0 : Multiset G)) := Multiset.cons_swap a d _
        _ = _ := congrArg (fun q : Multiset G => d ::ₘ q)
          (Multiset.cons_swap a d (0 : Multiset G))
    have hPair := (Multiset.cons_inj_right a).mp (hm.trans hSwap.symm)
    rcases pair_eq_cases hPair with ⟨had, _⟩ | ⟨had, _⟩
    · exact h had
    · exact h had
  refine ⟨had, ?_⟩
  rw [← had] at hs
  exact add_left_cancel hs

/-- The doubled positive sum map is injective on ordered pairs of A. -/
theorem doubled_sum_injOn
    {A : Finset G} (hB3 : IsB3 A) :
    Set.InjOn (fun p : G × G => p.1 + p.1 + p.2) ((A ×ˢ A : Finset (G × G)) : Set (G × G)) := by
  intro p hp q hq heq
  rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
  rcases Finset.mem_product.mp hq with ⟨hq₁, hq₂⟩
  obtain ⟨h₁, h₂⟩ := doubled_sum_eq_coordinates hB3 hp₁ hp₂ hq₁ hq₂ heq
  exact Prod.ext h₁ h₂

/-- The doubled positive minus negative map is also injective on A squared. -/
theorem doubled_sub_injOn
    {A : Finset G} (hB3 : IsB3 A) :
    Set.InjOn (fun p : G × G => p.1 + p.1 - p.2) ((A ×ˢ A : Finset (G × G)) : Set (G × G)) := by
  intro p hp q hq heq
  rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
  rcases Finset.mem_product.mp hq with ⟨hq₁, hq₂⟩
  change p.1 + p.1 - p.2 = q.1 + q.1 - q.2 at heq
  have hSum : p.1 + p.1 + q.2 = q.1 + q.1 + p.2 := by
    calc
      _ = (p.1 + p.1 - p.2) + (p.2 + q.2) := by abel
      _ = (q.1 + q.1 - q.2) + (p.2 + q.2) := by rw [heq]
      _ = _ := by abel
  obtain ⟨h₁, h₂⟩ := doubled_sum_eq_coordinates hB3 hp₁ hq₂ hq₁ hp₂ hSum
  exact Prod.ext h₁ h₂.symm

def doubledSumImage (A : Finset G) : Finset G :=
  (A ×ˢ A).image (fun p : G × G => p.1 + p.1 + p.2)

theorem card_doubledSumImage {A : Finset G} (hB3 : IsB3 A) :
    (doubledSumImage A).card = A.card ^ 2 := by
  rw [doubledSumImage, Finset.card_image_of_injOn (doubled_sum_injOn hB3),
    Finset.card_product, pow_two]

theorem card_doubledImage {A : Finset G} (hB3 : IsB3 A) :
    (doubledImage A).card = A.card ^ 2 := by
  rw [doubledImage, Finset.card_image_of_injOn (doubled_sub_injOn hB3),
    Finset.card_product, pow_two]

end W34GroupSigned
