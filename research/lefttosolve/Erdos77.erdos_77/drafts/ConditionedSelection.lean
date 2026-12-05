import PrioritySelection
import Mathlib.Tactic.Ring

namespace Erdos77ConditionedSelection

variable {I V : Type*}

def Hits (R : I → Finset V) (H : V → Prop) : Prop :=
  ∀ i, ∃ v ∈ R i, H v

def OutsideHits (R : I → Finset V) (B : Finset V) (H : V → Prop)
    (i : I) : Prop :=
  ∃ v ∈ R i, v ∉ B ∧ H v

theorem outside_hits_congr (R : I → Finset V) (B : Finset V)
    (H H' : V → Prop) (hout : ∀ v, v ∉ B → (H v ↔ H' v)) (i : I) :
    OutsideHits R B H i ↔ OutsideHits R B H' i := by
  constructor
  · rintro ⟨v, hv, hn, hh⟩
    exact ⟨v, hv, hn, (hout v hn).mp hh⟩
  · rintro ⟨v, hv, hn, hh⟩
    exact ⟨v, hv, hn, (hout v hn).mpr hh⟩

theorem hits_split (R : I → Finset V) (B : Finset V) (H : V → Prop)
    (hlinear : ∀ i, ∀ p ∈ B, ∀ q ∈ B, p ∈ R i → q ∈ R i → p = q) :
    Hits R H ↔
      (∀ i, (∀ v ∈ R i, v ∉ B) → OutsideHits R B H i) ∧
      (∀ p ∈ B, ∀ i, p ∈ R i → H p ∨ OutsideHits R B H i) := by
  classical
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨v, hv, hh⟩ := h i
      exact ⟨v, hv, hi v hv, hh⟩
    · intro p hp i hpi
      obtain ⟨v, hv, hh⟩ := h i
      by_cases hb : v ∈ B
      · left
        have he : p = v := hlinear i p hp v hb hpi hv
        exact he.symm ▸ hh
      · exact Or.inr ⟨v, hv, hb, hh⟩
  · rintro ⟨hdis, hloc⟩ i
    by_cases he : ∃ p ∈ B, p ∈ R i
    · obtain ⟨p, hp, hpi⟩ := he
      rcases hloc p hp i hpi with hh | ⟨v, hv, _, hh⟩
      · exact ⟨p, hpi, hh⟩
      · exact ⟨v, hv, hh⟩
    · have hd : ∀ v ∈ R i, v ∉ B := by
        intro v hv hb
        exact he ⟨v, hb, hv⟩
      obtain ⟨v, hv, _, hh⟩ := hdis i hd
      exact ⟨v, hv, hh⟩

/-- A recursively presented finite Boolean cube; all weights may differ. -/
def Bits : ℕ → Type
  | 0 => Unit
  | n + 1 => Bool × Bits n

def cubeLe : (n : ℕ) → Bits n → Bits n → Prop
  | 0, _, _ => True
  | n + 1, x, y => (x.1 = true → y.1 = true) ∧ cubeLe n x.2 y.2

theorem cubeLe_refl (n : ℕ) : ∀ x : Bits n, cubeLe n x x := by
  induction n with
  | zero =>
    intro x
    trivial
  | succ n ih =>
    intro x
    exact ⟨fun h => h, ih x.2⟩

def mix (p a b : ℝ) : ℝ := (1 - p) * a + p * b

theorem mix_mono {p a b c d : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hac : a ≤ c) (hbd : b ≤ d) : mix p a b ≤ mix p c d := by
  unfold mix
  exact add_le_add (mul_le_mul_of_nonneg_left hac (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left hbd hp.1)

theorem mix_covariance {p a b c d : ℝ} (hp : 0 ≤ p ∧ p ≤ 1)
    (hab : a ≤ b) (hcd : c ≤ d) :
    mix p a b * mix p c d ≤ mix p (a * c) (b * d) := by
  have hnonneg : 0 ≤ p * (1 - p) * (b - a) * (d - c) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2))
      (sub_nonneg.mpr hab)) (sub_nonneg.mpr hcd)
  have hid : mix p (a * c) (b * d) - mix p a b * mix p c d =
      p * (1 - p) * (b - a) * (d - c) := by
    unfold mix
    ring
  apply sub_nonneg.mp
  rw [hid]
  exact hnonneg

def average : (n : ℕ) → (Fin n → ℝ) → (Bits n → ℝ) → ℝ
  | 0, _, f => f ()
  | n + 1, q, f =>
      mix (q 0)
        (average n (fun i => q i.succ) (fun x => f (false, x)))
        (average n (fun i => q i.succ) (fun x => f (true, x)))

theorem average_mono (n : ℕ) :
    ∀ (q : Fin n → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
      ∀ (f g : Bits n → ℝ), (∀ x, f x ≤ g x) →
        average n q f ≤ average n q g := by
  induction n with
  | zero =>
    intro q hq f g hfg
    exact hfg ()
  | succ n ih =>
    intro q hq f g hfg
    let q' : Fin n → ℝ := fun i => q i.succ
    have hq' : ∀ i, 0 ≤ q' i ∧ q' i ≤ 1 := fun i => hq i.succ
    change mix (q 0) (average n q' (fun x => f (false, x)))
      (average n q' (fun x => f (true, x))) ≤
      mix (q 0) (average n q' (fun x => g (false, x)))
      (average n q' (fun x => g (true, x)))
    exact mix_mono (hq 0)
      (ih q' hq' _ _ (fun x => hfg (false, x)))
      (ih q' hq' _ _ (fun x => hfg (true, x)))

/-- Harris's positive association for independent, non-identically biased bits. -/
theorem average_harris (n : ℕ) :
    ∀ (q : Fin n → ℝ), (∀ i, 0 ≤ q i ∧ q i ≤ 1) →
      ∀ (f g : Bits n → ℝ),
        (∀ x y, cubeLe n x y → f x ≤ f y) →
        (∀ x y, cubeLe n x y → g x ≤ g y) →
        average n q f * average n q g ≤ average n q (fun x => f x * g x) := by
  induction n with
  | zero =>
    intro q hq f g hf hg
    exact le_rfl
  | succ n ih =>
    intro q hq f g hf hg
    let q' : Fin n → ℝ := fun i => q i.succ
    have hq' : ∀ i, 0 ≤ q' i ∧ q' i ≤ 1 := fun i => hq i.succ
    let f0 : Bits n → ℝ := fun x => f (false, x)
    let f1 : Bits n → ℝ := fun x => f (true, x)
    let g0 : Bits n → ℝ := fun x => g (false, x)
    let g1 : Bits n → ℝ := fun x => g (true, x)
    have hf0 : ∀ x y, cubeLe n x y → f0 x ≤ f0 y := by
      intro x y hxy
      exact hf (false, x) (false, y) ⟨fun h => h, hxy⟩
    have hf1 : ∀ x y, cubeLe n x y → f1 x ≤ f1 y := by
      intro x y hxy
      exact hf (true, x) (true, y) ⟨fun h => h, hxy⟩
    have hg0 : ∀ x y, cubeLe n x y → g0 x ≤ g0 y := by
      intro x y hxy
      exact hg (false, x) (false, y) ⟨fun h => h, hxy⟩
    have hg1 : ∀ x y, cubeLe n x y → g1 x ≤ g1 y := by
      intro x y hxy
      exact hg (true, x) (true, y) ⟨fun h => h, hxy⟩
    have hfa : average n q' f0 ≤ average n q' f1 := by
      apply average_mono n q' hq' f0 f1
      intro x
      exact hf (false, x) (true, x) ⟨by simp, cubeLe_refl n x⟩
    have hga : average n q' g0 ≤ average n q' g1 := by
      apply average_mono n q' hq' g0 g1
      intro x
      exact hg (false, x) (true, x) ⟨by simp, cubeLe_refl n x⟩
    change mix (q 0) (average n q' f0) (average n q' f1) *
      mix (q 0) (average n q' g0) (average n q' g1) ≤
      mix (q 0) (average n q' (fun x => f0 x * g0 x))
        (average n q' (fun x => f1 x * g1 x))
    exact (mix_covariance (hq 0) hfa hga).trans
      (mix_mono (hq 0) (ih q' hq' f0 g0 hf0 hg0) (ih q' hq' f1 g1 hf1 hg1))


/-- Remove a subset of a red hitting set, replacing all its obligations. -/
theorem exchange_hits [DecidableEq V] (R : I → Finset V) (H C T : Finset V)
    (hH : Hits R (fun v => v ∈ H))
    (hT : ∀ i, ∀ v ∈ C, v ∈ R i → ∃ u ∈ R i, u ∈ T) :
    Hits R (fun v => v ∈ (H \ C) ∪ T) := by
  intro i
  obtain ⟨v, hv, hvH⟩ := hH i
  by_cases hvC : v ∈ C
  · obtain ⟨u, hu, huT⟩ := hT i v hvC hv
    exact ⟨u, hu, Finset.mem_union.mpr (Or.inr huT)⟩
  · exact ⟨v, hv, Finset.mem_union.mpr
      (Or.inl (Finset.mem_sdiff.mpr ⟨hvH, hvC⟩))⟩

/-- Every set of obligations removed from a minimum hitting set costs at least
as many replacement variables. No opposite-linearity hypothesis is needed. -/
theorem minimum_exchange_card [DecidableEq V] (R : I → Finset V)
    (H C T : Finset V) (hH : Hits R (fun v => v ∈ H))
    (hmin : ∀ H' : Finset V, Hits R (fun v => v ∈ H') → H.card ≤ H'.card)
    (hC : C ⊆ H)
    (hT : ∀ i, ∀ v ∈ C, v ∈ R i → ∃ u ∈ R i, u ∈ T) :
    C.card ≤ T.card := by
  have hm := hmin ((H \ C) ∪ T) (exchange_hits R H C T hH hT)
  have hu := Finset.card_union_le (H \ C) T
  rw [Finset.card_sdiff_of_subset hC] at hu
  have hc := Finset.card_le_card hC
  omega

end Erdos77ConditionedSelection

#print axioms Erdos77ConditionedSelection.outside_hits_congr
#print axioms Erdos77ConditionedSelection.hits_split
#print axioms Erdos77ConditionedSelection.cubeLe_refl
#print axioms Erdos77ConditionedSelection.mix_mono
#print axioms Erdos77ConditionedSelection.mix_covariance
#print axioms Erdos77ConditionedSelection.average_mono
#print axioms Erdos77ConditionedSelection.average_harris
#print axioms Erdos77ConditionedSelection.exchange_hits
#print axioms Erdos77ConditionedSelection.minimum_exchange_card
