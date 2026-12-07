import Extrema
import Maximal84

namespace Erdos142Interval90.Width84Window

open Erdos142Interval90.SparseMidpoint
open Erdos142Interval90.Width84Maximal
open FourTermInterval.Extrema

/-- The remaining classification obligation on 84 labelled sites. -/
def Classification : Prop :=
  ∀ f : Nat → Bool, Free f 84 → 39 ≤ (List.range 84).countP f →
    ∃ w ∈ extremalWords, Known f 84 w

theorem window_upper (catalogue : Classification) {s : Nat → Bool}
    (free : Free s 90) (large : 40 ≤ (List.range 90).countP s)
    (a : Nat) (fits : a ≤ 6) :
    (List.range 84).countP (fun i => s (a+i)) ≤ 38 := by
  by_contra tooLarge
  have localFree := free_offset free a 84 (by omega)
  obtain ⟨w, member, present⟩ := catalogue _ localFree (by omega)
  have placed : w <<< a ∈ placements := by
    apply List.mem_flatMap.mpr
    exact ⟨w, member, List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩⟩
  have locked := (maximal placed free (known_offset present (by omega))).2
  omega

/-- Split a 90-site board into the selected 84-site window and its two ends. -/
theorem exterior_lower (catalogue : Classification) {s : Nat → Bool}
    (free : Free s 90) {n a : Nat} (large : 40 ≤ n)
    (enough : n ≤ (List.range 90).countP s) (fits : a ≤ 6) :
    n-38 ≤ (List.range a).countP s +
      (List.range (6-a)).countP (fun j => s (84+a+j)) := by
  have cap := window_upper catalogue free (by omega) a fits
  have outer := count_split s a (84+(6-a))
  have inner := count_split (fun j => s (a+j)) 84 (6-a)
  rw [show a+(84+(6-a))=90 by omega] at outer
  have ends : (fun j => s (a+(84+j))) = (fun j => s (84+a+j)) := by
    funext j
    congr 1 <;> omega
  rw [ends] at inner
  omega

private theorem mask_bound (s : Nat → Bool) (i n : Nat) : mask s i n < 2^n := by
  induction n generalizing i with
  | zero => decide
  | succ n ih =>
    have smaller := ih (i+1)
    rw [mask, Nat.pow_succ]
    split <;> omega

private theorem mask_known (s : Nat → Bool) (a n : Nat) :
    Known (fun j => s (a+j)) n (mask s a n) := by
  intro j bit
  have inside : j < n := by
    by_contra outside
    have range := Nat.lt_of_lt_of_le (mask_bound s a n)
      (Nat.pow_le_pow_right Nat.zero_lt_two (show n ≤ j by omega))
    exact Bool.noConfusion ((Nat.testBit_lt_two_pow range).symm.trans bit)
  exact ⟨inside, (mask_testBit s a n j inside).symm.trans bit⟩

def outside (left right a : Nat) : Nat :=
  (List.range a).countP left.testBit +
    (List.range (6-a)).countP (fun j => right.testBit (a+j))

def reverseSix (w : Nat) : Nat := mask (fun j => w.testBit (5-j)) 0 6

def admissible (demand c : Nat) : Bool :=
  let left := c/64
  let right := c%64
  clean 6 left && clean 6 right &&
    (List.range 7).all (fun a => decide (demand ≤ outside left right a))

def boundaryCodes (demand : Nat) : List Nat := (List.range 4096).filter (admissible demand)

def mirror (c : Nat) : Nat := 64 * reverseSix (c%64) + reverseSix (c/64)

def representatives (demand : Nat) : List Nat :=
  (boundaryCodes demand).filter fun c => decide (c/64 ≤ reverseSix (c%64))

/-- Low six bits encode sites 84 to 89. High six bits encode sites zero to five. -/
theorem physical_boundary (catalogue : Classification) {s : Nat → Bool}
    (free : Free s 90) {n : Nat} (large : 40 ≤ n) (enough : n ≤ (List.range 90).countP s) :
    64 * mask s 0 6 + mask s 84 6 ∈ boundaryCodes (n-38) := by
  let lo := mask s 0 6
  let hi := mask s 84 6
  have hlo : lo < 64 := mask_bound s 0 6
  have hhi : hi < 64 := mask_bound s 84 6
  have first := clean_of_known (free_offset free 0 6 (by decide)) (mask_known s 0 6)
  have last := clean_of_known (free_offset free 84 6 (by decide)) (mask_known s 84 6)
  change 64*lo+hi ∈ boundaryCodes (n-38)
  unfold boundaryCodes
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  unfold admissible
  simp only [show (64*lo+hi)/64=lo by omega, show (64*lo+hi)%64=hi by omega,
    Bool.and_eq_true]
  refine ⟨⟨first, last⟩, List.all_eq_true.mpr ?_⟩
  intro a ha
  have fit : a ≤ 6 := by have := List.mem_range.mp ha; omega
  have required := exterior_lower catalogue free large enough (a := a) fit
  apply decide_eq_true
  unfold outside
  have l : (List.range a).countP lo.testBit = (List.range a).countP s := by
    apply List.countP_congr
    intro j hj
    have inRange := List.mem_range.mp hj
    simpa only [Nat.zero_add, lo] using mask_testBit s 0 6 j (by omega)
  have r : (List.range (6-a)).countP (fun j => hi.testBit (a+j)) =
      (List.range (6-a)).countP (fun j => s (84+a+j)) := by
    apply List.countP_congr
    intro j hj
    have inRange := List.mem_range.mp hj
    simpa only [Nat.add_assoc, hi] using mask_testBit s 84 6 (a+j) (by omega)
  rwa [l,r]

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def covered (d c : Nat) : Bool :=
  decide (c/64 ≤ reverseSix (c%64)) ||
    ((decide (mirror c < 4096) && admissible d (mirror c)) &&
      decide ((mirror c)/64 ≤ reverseSix ((mirror c)%64)))

private theorem covered_all : ([3,4] : List Nat).all
    (fun d => (boundaryCodes d).all (covered d)) = true := by decide +kernel

theorem reflection_reduction {d c : Nat} (demand : d = 3 ∨ d = 4)
    (member : c ∈ boundaryCodes d) :
    c ∈ representatives d ∨ mirror c ∈ representatives d := by
  have known : d ∈ ([3,4] : List Nat) := by rcases demand with h | h <;> simp [h]
  have h := List.all_eq_true.mp (List.all_eq_true.mp covered_all d known) c member
  rcases Bool.or_eq_true.mp h with normal | flipped
  · exact Or.inl (List.mem_filter.mpr ⟨member, normal⟩)
  · obtain ⟨both, order⟩ := Bool.and_eq_true.mp flipped
    obtain ⟨fits, ok⟩ := Bool.and_eq_true.mp both
    have hm : mirror c ∈ boundaryCodes d :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (of_decide_eq_true fits), ok⟩
    exact Or.inr (List.mem_filter.mpr ⟨hm, order⟩)

theorem forty_two_counts : (boundaryCodes 4).length = 117 ∧ (representatives 4).length = 63 := by
  decide +kernel

theorem forty_one_counts : (boundaryCodes 3).length = 797 ∧ (representatives 3).length = 409 := by
  decide +kernel

end Erdos142Interval90.Width84Window
