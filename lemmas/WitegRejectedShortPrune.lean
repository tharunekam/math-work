import WitegRejectedHorizon
import WitegRefinedTagMass
import WitegRecordedBlock
namespace WitegRejectedHorizon
open WitegForest WitegRefinedPrices WitegRejectedDispatch

def chargesPrice (tags : List Nat) (f : Nat → Nat) : Fraction :=
  Fraction.product (tags.map fun q => ceiling (f q))

private theorem prices_positive {tags : List Nat} {f : Nat → Nat}
    (hf : ∀ q ∈ tags, 2 ≤ f q) : ∀ x ∈ tags.map (fun q => ceiling (f q)), 0 < x.den := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  have := hf q hq
  change 0 < f q - 1
  omega

private theorem mass_nonneg (xs : List Fraction) : 0 ≤ Fraction.ratProduct xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Rat.mul_nonneg (WitegRecordedBlock.nonnegative ..) ih

private theorem prices_mono (tags : List Nat) (f g : Nat → Nat)
    (hf : ∀ q ∈ tags, 2 ≤ f q) (fg : ∀ q ∈ tags, f q ≤ g q) :
    Fraction.value (chargesPrice tags g) ≤ Fraction.value (chargesPrice tags f) := by
  unfold chargesPrice
  rw [Fraction.value_product _ (prices_positive fun q h => Nat.le_trans (hf q h) (fg q h)),
      Fraction.value_product _ (prices_positive hf)]
  induction tags with
  | nil => exact Rat.le_refl
  | cons q qs ih =>
    change Fraction.value (ceiling (g q)) * _ ≤ Fraction.value (ceiling (f q)) * _
    have hcap : Fraction.value (ceiling (g q)) ≤ Fraction.value (ceiling (f q)) := by
      simpa only [Fraction.value_eq_div, ceiling, cap] using cap_antitone (hf q (by simp)) (fg q (by simp))
    have rest := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp)) (fun p hp => fg p (List.mem_cons_of_mem _ hp))
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hcap (mass_nonneg _))
      (Rat.mul_le_mul_of_nonneg_left rest (WitegRecordedBlock.nonnegative ..))

def horizonCap (c : Config) (L : Nat) (tags : List Nat) (k : Nat) : Fraction :=
  chargesPrice tags (fun q => max L (max (2*q-1) (shortFloor c L tags q k)))

theorem horizon_value (c : Config) {L : Nat} (hL : 2 ≤ L) (tags : List Nat) (k : Nat) :
    Fraction.value (capacity c L tags) ≤ Fraction.value (horizonCap c L tags k) := by
  rw [capacity_full]
  apply prices_mono
  · intro q _
    exact Nat.le_trans hL (Nat.le_max_left ..)
  · intro q _
    exact Nat.max_le.mpr ⟨Nat.le_max_left .., Nat.le_trans (Nat.max_le.mpr
      ⟨Nat.le_max_left .., Nat.le_trans (shortFloor_le_full c L tags q k) (Nat.le_max_right ..)⟩)
      (Nat.le_max_right ..)⟩

private theorem product_pos {xs : List Fraction} (pos : ∀ x ∈ xs, 0 < x.den) :
    0 < (Fraction.product xs).den := (Fraction.product_rep xs pos).stored_pos

theorem prune_test_mono (r b t a a' : Fraction)
    (hr : 0 < r.den) (hb : 0 < b.den) (ht : 0 < t.den) (ha : 0 < a.den) (ha' : 0 < a'.den)
    (bound : Fraction.value a ≤ Fraction.value a')
    (under : (Fraction.product [r,b,t,a']).lt target = true) :
    (Fraction.product [r,b,t,a]).lt target = true := by
  have small : ∀ x ∈ [r,b,t,a], 0 < x.den := by simp [hr,hb,ht,ha]
  have big : ∀ x ∈ [r,b,t,a'], 0 < x.den := by simp [hr,hb,ht,ha']
  apply (Fraction.value_lt (product_pos small) (by decide)).2
  have h := (Fraction.value_lt (product_pos big) (by decide)).1 under
  rw [Fraction.value_product _ small]
  rw [Fraction.value_product _ big] at h
  simp only [Fraction.ratProduct, Rat.mul_one] at h ⊢
  apply Rat.not_le.mp
  intro back
  apply (Rat.not_le.mpr h)
  apply Rat.le_trans back
  apply Rat.mul_le_mul_of_nonneg_left _ (WitegRecordedBlock.nonnegative ..)
  apply Rat.mul_le_mul_of_nonneg_left _ (WitegRecordedBlock.nonnegative ..)
  exact Rat.mul_le_mul_of_nonneg_left bound (WitegRecordedBlock.nonnegative ..)

theorem prune_at_horizon (c : Config) (s : State) (d L k : Nat) (t a : Fraction)
    (hL : 2 ≤ L) (hj : jumpOf s = L) (ht : terminalCap c L = t)
    (hcap : horizonCap c L s.tags k = a)
    (hr : 0 < s.ratio.den) (hb : 0 < c.base.den) (htp : 0 < t.den)
    (hu : (Fraction.product [s.ratio,c.base,t,a]).lt target = true) :
    (visit c (d+1) s).unresolved = 0 := by
  have cap0 : 0 < (capacity c L s.tags).den := by
    rw [capacity_full]
    exact product_pos (prices_positive (fun _ _ => Nat.le_trans hL (Nat.le_max_left ..)))
  have short0 : 0 < a.den := by
    rw [← hcap]
    exact product_pos (prices_positive (fun _ _ => Nat.le_trans hL (Nat.le_max_left ..)))
  have va := horizon_value c hL s.tags k
  rw [hcap] at va
  exact prune_either c s d L t _ hj ht rfl
    (prune_test_mono _ _ _ _ _ hr hb htp cap0 short0 va hu)
#print axioms prune_at_horizon
end WitegRejectedHorizon
