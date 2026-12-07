import PublicCountWindow
import Orientation
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H1_R3_H2_R1_H1_R2

namespace Erdos142Interval90.RegisteredHalves
open FourTermInterval FourAP90

/-- Transfer a bound at an exact physical half-population to the registered Finset split. -/
theorem transfer (k : Nat)
    (bound : ∀ f : Nat → Bool, Free f 90 → count f 0 45 = k → count f 0 90 ≤ 40)
    (T : Finset ℕ) (inside : T ⊆ Finset.Icc 1 90) (free : (T : Set ℕ).IsAPOfLengthFree 4)
    (population : max (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬i ≤ 45)).card = k) :
    min (T.filter (fun i => i ≤ 45)).card (T.filter (fun i => ¬i ≤ 45)).card ≤ 40-k := by
  let a := (T.filter (fun i => i ≤ 45)).card
  let b := (T.filter (fun i => ¬i ≤ 45)).card
  change max a b = k at population
  change min a b ≤ 40-k
  have whole : count (selected T) 0 90 = T.card := by
    rw [registered_window_count]
    apply congrArg Finset.card
    apply Finset.filter_eq_self.mpr
    intro x hx
    have h := Finset.mem_Icc.mp (inside hx)
    omega
  have left : count (selected T) 0 45 = a := by
    rw [registered_window_count]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Nat.zero_add]
    constructor
    · rintro ⟨member,_,hi⟩
      exact ⟨member,hi⟩
    · rintro ⟨member,hi⟩
      exact ⟨member,(Finset.mem_Icc.mp (inside member)).1,hi⟩
  have right : count (selected T) 45 45 = b := by
    rw [registered_window_count]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨member,lo,_⟩
      exact ⟨member,by omega⟩
    · rintro ⟨member,lo⟩
      have hi := (Finset.mem_Icc.mp (inside member)).2
      exact ⟨member,by omega,by omega⟩
  have legal := selected_free free 90
  have total : a+b = T.card := T.card_filter_add_card_filter_not (fun i => i ≤ 45)
  rcases Nat.le_total a b with ab | ba
  · have largest : b=k := by simpa only [Nat.max_eq_right ab] using population
    have mirror := Orientation.count_reflect (selected T) 90 0 45 (by decide)
    have card := Orientation.count_reflect (selected T) 90 0 90 (by decide)
    have limit := bound (Orientation.reflect 90 (selected T)) (Orientation.free_reflect legal)
      (mirror.trans (right.trans largest))
    rw [Nat.min_eq_left ab]
    omega
  · have largest : a=k := by simpa only [Nat.max_eq_left ba] using population
    have limit := bound (selected T) legal (left.trans largest)
    rw [Nat.min_eq_right ba]
    omega

end Erdos142Interval90.RegisteredHalves
