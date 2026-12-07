import InteriorCapacity

namespace Erdos142Interval90.ExteriorSearch
open FourTermInterval
open Erdos142Interval90.BitPropagation Erdos142Interval90.InteriorCapacity
open Erdos142Interval90.SparseMidpoint (Known extend_known)

def possible (cap : Nat → Nat) (l r req pool : Nat) : Bool :=
  decide ((req &&& pool) = req ∧
    count req.testBit 0 45 ≤ l ∧ count req.testBit 45 45 ≤ r ∧
    l ≤ count pool.testBit 0 6 + blockUpper cap pool req 6 20 + blockUpper cap pool req 26 19 ∧
    r ≤ blockUpper cap pool req 45 20 + blockUpper cap pool req 65 19 + count pool.testBit 84 6)

private theorem known_le {n req : Nat} {s : Nat → Bool} (h : Known s n req) (a m : Nat) :
    count req.testBit a m ≤ count s a m :=
  count_monotone (fun j on => (h j on).2) a m

theorem feasible {s : Nat → Bool} {req pool l r : Nat} {cap : Nat → Nat}
    (cert : Capacity cap) (free : Free s 90) (known : Known s 90 req)
    (supported : Supports s 90 pool) (left : count s 0 45 = l)
    (right : count s 45 45 = r) : possible cap l r req pool = true := by
  apply decide_eq_true
  have inclusion : req &&& pool = req := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases on : req.testBit j with
    | false => rfl
    | true =>
      obtain ⟨inside,chosen⟩ := known j on
      simp [supported j inside chosen]
  have low : count s 0 6 ≤ count pool.testBit 0 6 :=
    MaskCapacity.count_le_on 0 6 (fun j _ within => supported j (by omega))
  have high : count s 84 6 ≤ count pool.testBit 84 6 :=
    MaskCapacity.count_le_on 84 6 (fun j _ within => supported j (by omega))
  have leftBlocks := two_blocks (w := req) (a := 6) cert free supported (by decide)
  have rightBlocks := two_blocks (w := req) (a := 45) cert free supported (by decide)
  have splitLeft := sum_blocks s 0 6 39
  have splitRight := sum_blocks s 45 39 6
  have selectedL := known_le known 0 45
  have selectedR := known_le known 45 45
  exact ⟨inclusion, by omega, by omega, by omega, by omega⟩

def steps : List Nat := List.range' 1 29

private theorem positive : ∀ d ∈ steps, 0 < d := by
  intro d h
  exact (List.mem_range'_1.mp h).1

def reject (cap : Nat → Nat) (l r : Nat) : List Nat → Nat → Nat → Bool
  | [], req, pool => !possible cap l r req pool
  | j::js, req, pool =>
    !possible cap l r req pool ||
      (if !pool.testBit j || req.testBit j then reject cap l r js req pool
       else
         let next := req ||| 2^j
         reject cap l r js req (erase pool (2^j)) &&
           reject cap l r js next (erase pool (forbidden next steps)))

theorem reject_sound {s : Nat → Bool} {l r : Nat} {cap : Nat → Nat}
    (cert : Capacity cap) (free : Free s 90) (left : count s 0 45 = l)
    (right : count s 45 45 = r) (sites : List Nat) (inside : ∀ j ∈ sites, j < 90)
    {req pool : Nat} (known : Known s 90 req) (supported : Supports s 90 pool)
    (closed : reject cap l r sites req pool = true) : False := by
  induction sites generalizing req pool with
  | nil =>
    have live := feasible cert free known supported left right
    simp [reject, live] at closed
  | cons j js ih =>
    have live := feasible cert free known supported left right
    have tail : ∀ i ∈ js, i < 90 := fun i h => inside i (List.mem_cons_of_mem _ h)
    simp only [reject, live, Bool.not_true, Bool.false_or] at closed
    split at closed
    · exact ih tail known supported closed
    · obtain ⟨lo,hi⟩ := Bool.and_eq_true.mp closed
      cases on : s j with
      | false => exact ih tail known (remove_unchosen supported on) lo
      | true =>
        have larger := extend_known known (inside j (by simp)) on
        exact ih tail larger (propagate free larger supported steps positive) hi

theorem supported_initial {s : Nat → Bool} {absent : Nat}
    (missing : ∀ i < 90, absent.testBit i = true → s i = false) :
    Supports s 90 (erase (2^90-1) absent) := by
  refine retain (blocked := absent) (pool := 2^90-1) ?_ missing
  intro j hj _
  have all : (List.range 90).all (fun i => (2^90-1 : Nat).testBit i) = true := by decide +kernel
  exact List.all_eq_true.mp all j (List.mem_range.mpr hj)

theorem refute_masks {s : Nat → Bool} {l r req absent : Nat} {cap : Nat → Nat}
    (cert : Capacity cap) (free : Free s 90) (left : count s 0 45 = l)
    (right : count s 45 45 = r) (known : Known s 90 req)
    (missing : ∀ i < 90, absent.testBit i = true → s i = false)
    (replay : reject cap l r (List.range' 6 78) req
      (erase (erase (2^90-1) absent) (forbidden req steps)) = true) : False := by
  refine reject_sound cert free left right (List.range' 6 78) ?_ known
    (propagate free known (supported_initial missing) steps positive) replay
  intro j hj
  have h := (List.mem_range'_1.mp hj).2
  omega

end Erdos142Interval90.ExteriorSearch
