import MaskedTemplate

namespace Erdos142Interval90.Boundary.CrossingSplit
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.Boundary.ProjectedBound

/-- Sites u,v in the right half complete a four-term progression from two selected left sites. -/
def ordered (left u v : Nat) : Bool :=
  let d := v-u
  let a := 45+u-2*d
  decide (0 < d ∧ a+d < 45 ∧ a+2*d = 45+u ∧ a+3*d = 45+v ∧
    left.testBit a = true ∧ left.testBit (a+d) = true)

theorem ordered_excludes {s : Nat → Bool} {u v : Nat} (free : Free s 90)
    (inside : v < 22) (edge : ordered (mask s 0 45) u v = true)
    (first : s (45+u) = true) (second : s (45+v) = true) : False := by
  let d := v-u
  let a := 45+u-2*d
  have h : 0 < d ∧ a+d < 45 ∧ a+2*d = 45+u ∧ a+3*d = 45+v ∧
      (mask s 0 45).testBit a = true ∧ (mask s 0 45).testBit (a+d) = true :=
    of_decide_eq_true edge
  obtain ⟨pos,room,third,last,h0,h1⟩ := h
  have selected (i : Nat) (hi : i < 45) (on : (mask s 0 45).testBit i = true) : s i = true := by
    simpa only [mask_testBit s 0 45 i hi, Nat.zero_add] using on
  exact free a d pos (by omega) (selected a (by omega) h0) (selected (a+d) room h1)
    (third.symm ▸ first) (last.symm ▸ second)

def neighbors (left pivot : Nat) : Nat :=
  mask (fun j => ordered left pivot j || ordered left j pivot) 0 22

theorem neighbors_absent {s : Nat → Bool} {p q : Nat} (free : Free s 90)
    (hp : p < 22) (hq : q < 22) (chosen : s (45+p) = true) (on : s (45+q) = true) :
    (neighbors (mask s 0 45) p).testBit q = false := by
  apply Bool.eq_false_iff.mpr
  intro present
  simp only [neighbors,mask_testBit _ 0 22 q hq,Nat.zero_add,Bool.or_eq_true] at present
  rcases present with forward | backward
  · exact ordered_excludes free hq forward chosen on
  · exact ordered_excludes free hp backward on chosen

def erase (available removed : Nat) := available ^^^ (available &&& removed)

theorem erase_at {a b i : Nat} (keep : a.testBit i = true) (clear : b.testBit i = false) :
    (erase a b).testBit i = true := by
  simp [erase,Nat.testBit_xor,Nat.testBit_and,keep,clear]

/-- Both outcomes of the pivot retain a projected upper bound. Choosing it
removes every original right site forming a progression with that pivot
and two actual selected left sites. -/
theorem split {s : Nat → Bool} {p k : Nat} (free : Free s 90) (early : p < 22)
    (off : Upper (erase (allowed (mask s 0 45)) (2^p)) k)
    (on : Upper (erase (allowed (mask s 0 45)) (neighbors (mask s 0 45) p)) k) :
    count s 0 90 ≤ count s 0 45 + k := by
  let u := fun i => s (45+i)
  have good : Free u 45 := free_translate free (by decide : 45+45≤90)
  have bound : count u 0 45 ≤ k := by
    cases chosen : s (45+p) with
    | false =>
      apply off u good
      intro i hi selected
      apply erase_at (allowed_at free hi selected)
      apply Bool.eq_false_iff.mpr
      intro hit
      have eq : i = p := by
        simp only [Nat.testBit_two_pow,decide_eq_true_eq] at hit
        omega
      subst i
      exact Bool.noConfusion (selected.symm.trans chosen)
    | true =>
      apply on u good
      intro i hi selected
      exact erase_at (allowed_at free hi selected) (neighbors_absent free early hi chosen selected)
  have moved : count u 0 45 = count s 45 45 := by simp only [u,count_translate,Nat.add_zero]
  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

theorem upper_of_subset {a b k : Nat} (h : Upper b k) (included : a &&& b = a) : Upper a k := by
  intro s free supported
  apply h s free
  intro i hi on
  have bits := congrArg (fun n : Nat => n.testBit i) included
  have bit := supported i hi on
  simpa only [Nat.testBit_and,bit,Bool.true_and] using bits

open Erdos142Interval90.MaskedTemplate

theorem lookup_upper {k a : Nat} {rows : List Entry} (known : Certified k rows)
    (hit : accepts rows a = true) : Upper a k := by
  obtain ⟨r,listed,inside⟩ := List.any_eq_true.mp hit
  exact upper_of_subset (known r listed) (of_decide_eq_true inside)

def atPivot (rows : List Entry) (left p : Nat) : Bool :=
  accepts rows (erase (allowed left) (2^p)) &&
    accepts rows (erase (allowed left) (neighbors left p))

theorem checked_pivot {k p : Nat} {rows : List Entry} {s : Nat → Bool}
    (known : Certified k rows) (free : Free s 90) (early : p < 22)
    (hit : atPivot rows (mask s 0 45) p = true) : count s 0 90 ≤ count s 0 45 + k := by
  obtain ⟨off,on⟩ := Bool.and_eq_true_iff.mp hit
  exact split free early (lookup_upper known off) (lookup_upper known on)

def covered (rows : List Entry) (left : Nat) : Bool :=
  accepts rows (allowed left) || (List.range 22).any (atPivot rows left)

theorem table_upper {k : Nat} {rows : List Entry} {s : Nat → Bool}
    (known : Certified k rows) (free : Free s 90) (hit : covered rows (mask s 0 45) = true) :
    count s 0 90 ≤ count s 0 45 + k := by
  rcases Bool.or_eq_true_iff.mp hit with direct | pivot
  · exact transfer_table known free direct
  · obtain ⟨p,member,ok⟩ := List.any_eq_true.mp pivot
    exact checked_pivot known free (List.mem_range.mp member) ok

theorem exact_left {s : Nat → Bool} {w p k : Nat} {rows : List Entry}
    (known : Certified k rows) (free : Free s 90) (origin : mask s 0 45 = w)
    (early : p < 22) (hit : atPivot rows w p = true)
    (weight : count w.testBit 0 45 + k ≤ 40) : count s 0 90 ≤ 40 := by
  have count_eq : count s 0 45 = count (mask s 0 45).testBit 0 45 := by
    apply FourTermInterval.GroupedMask.count_agree
    intro i _ inside
    simpa only [Nat.zero_add] using (mask_testBit s 0 45 i (by omega)).symm
  have tested : atPivot rows (mask s 0 45) p = true := by rw [origin]; exact hit
  have upper := checked_pivot known free early tested
  rw [origin] at count_eq
  omega

theorem singleton {a k : Nat} (proof : Upper a k) : Certified k [(a,0)] := by
  intro r member
  have eq : r = (a,0) := List.mem_singleton.mp member
  subst r
  exact proof

end Erdos142Interval90.Boundary.CrossingSplit
