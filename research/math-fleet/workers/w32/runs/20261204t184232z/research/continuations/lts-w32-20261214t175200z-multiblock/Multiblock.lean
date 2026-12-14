
namespace W32Multiblock

open scoped BigOperators

theorem high_of_product (q a b : ℝ) (hq : 0 < q) (hb : 0 ≤ b)
    (h : q^2 ≤ a*b) : q ≤ a ∨ q ≤ b := by
  by_contra! hn
  have h1 : 0 ≤ (q-a)*b := mul_nonneg (sub_nonneg.mpr hn.1.le) hb
  have h2 : 0 < q*(q-b) := mul_pos hq (sub_pos.mpr hn.2)
  nlinarith

theorem far_pair_cover {α : Type*} (w : α → α → ℝ) (t u v : α) (q : ℝ)
    (hq : 0 < q) (hpos : 0 ≤ w t v)
    (htri : w u v ≤ w t u*w t v) (hfar : q^2 ≤ w u v) :
    q ≤ w t u ∨ q ≤ w t v := by
  exact high_of_product q (w t u) (w t v) hq hpos (hfar.trans htri)

def bitWeight (p : ℝ) (a b : Bool) : ℝ := if a=b then 1 else p

theorem bit_weight_triangle (p : ℝ) (hp : 1 ≤ p) (a b c : Bool) :
    bitWeight p a c ≤ bitWeight p a b * bitWeight p b c := by
  have hpp : 1 ≤ p*p := by nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp)]
  cases a <;> cases b <;> cases c <;> simp [bitWeight] <;> linarith

theorem bit_weight_flip (p : ℝ) (a b : Bool) :
    bitWeight p a b * bitWeight p a (!b) = p := by
  cases a <;> cases b <;> simp [bitWeight]

/-- Disjoint attained fingerprint palettes can be summed, regardless of overlap
within a fingerprint class. -/
theorem fingerprint_sum_le_card {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset ι) (L : Finset α) (C : ι → Finset α) (f : α → ι)
    (hsub : ∀ i ∈ D, C i ⊆ L)
    (hf : ∀ i ∈ D, ∀ x ∈ C i, f x = i)
    (lb : ι → ℕ) (hlb : ∀ i ∈ D, lb i ≤ (C i).card) :
    (∑ i ∈ D, lb i) ≤ L.card := by
  classical
  have hd : (D : Set ι).PairwiseDisjoint C := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    exact hij ((hf i hi x hxi).symm.trans (hf j hj x hxj))
  have hU : D.biUnion C ⊆ L := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hsub i hi hxi
  calc
    (∑ i ∈ D, lb i) ≤ ∑ i ∈ D, (C i).card := Finset.sum_le_sum hlb
    _ = (D.biUnion C).card := (Finset.card_biUnion hd).symm
    _ ≤ L.card := Finset.card_le_card hU

/-- Each disjoint far pair forces a distinct high vertex. -/
theorem matching_high_count {α : Type*} [DecidableEq α]
    (S : Finset α) (E : Finset (α × α)) (high : α → Prop) [DecidablePred high]
    (hends : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    (hcover : ∀ e ∈ E, high e.1 ∨ high e.2)
    (hdisj : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ x,
      (x=e.1 ∨ x=e.2) → ¬ (x=e'.1 ∨ x=e'.2)) :
    E.card ≤ (S.filter high).card := by
  let pick : α × α → α := fun e => if high e.1 then e.1 else e.2
  have hp (e : α × α) : pick e=e.1 ∨ pick e=e.2 := by
    by_cases h : high e.1
    · left; simp [pick, h]
    · right; simp [pick, h]
  apply Finset.card_le_card_of_injOn pick
  · intro e he
    apply Finset.mem_filter.mpr
    constructor
    · rcases hp e with h | h
      · rw [h]; exact (hends e he).1
      · rw [h]; exact (hends e he).2
    · by_cases h : high e.1
      · change high (if high e.1 then e.1 else e.2)
        rw [if_pos h]
        exact h
      · change high (if high e.1 then e.1 else e.2)
        rw [if_neg h]
        exact (hcover e he).resolve_left h
  · intro e he e' he' heq
    by_contra hne
    apply hdisj e he e' he' hne (pick e) (hp e)
    rw [heq]
    exact hp e'

end W32Multiblock

namespace W32MultiblockWitness

def A : Finset (ℤ × ℤ) :=
  {(283,-2924),(-2924,-3207),(3207,283),(-3207,-283),(2924,3207),
    (-2924,283),(-2697,-3349),(-3349,-2697)}
def B : Finset (ℤ × ℤ) :=
  {(1051,3463),(3463,2412),(-2412,1051),(2412,-1051),(-3463,-2412),
    (3463,1051),(2076,3533),(3533,2076)}
def sq (a b : ℤ × ℤ) : ℤ :=
  (a.1-b.1)^2-(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2
def labels : Finset ℤ := (A.product B).image (fun z => sq z.1 z.2)
def fingerprint (L : ℤ) : ℕ := Nat.gcd 9457357 L.toNat
def part (d : ℕ) : Finset ℤ := labels.filter (fun L => fingerprint L=d)

theorem exact_palette : A.card=8 ∧ B.card=8 ∧ Disjoint A B ∧ labels.card=33 := by decide

theorem exact_parts : (part 1351051).card=6 ∧ (part 727489).card=5 ∧
    (part 91819).card=5 ∧ (part 1009).card=1 ∧ (part 9373).card=1 ∧
    (part 103).card=5 ∧ (part 13).card=5 ∧ (part 7).card=5 := by decide

theorem pinned_injective_counts :
    (A.filter (fun a => (B.image (sq a)).card=8)).card=8 ∧
    (B.filter (fun b => (A.image (fun a => sq a b)).card=8)).card=8 := by decide

theorem primitive : (126711 : ℤ) ∈ labels ∧ (458752 : ℤ) ∈ labels ∧
    Nat.gcd 126711 458752=1 := by decide

end W32MultiblockWitness
