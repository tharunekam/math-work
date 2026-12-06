import DensePopulation
import BoundarySites

namespace Erdos142Interval90.Fibre21
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue

/-- Bans on physical right sites forced by three already selected left sites. -/
def initialBans (left : Nat) := ((Boundary.bans left 22) % 2^22) <<< 45

private theorem high_bits {word i : Nat}
    (hit : ((word % 2^22) <<< 45).testBit i = true) :
    45 ≤ i ∧ i-45 < 22 ∧ word.testBit (i-45) = true := by
  simpa only [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Bool.and_eq_true, decide_eq_true_eq] using hit

theorem initial_absent {s : Nat → Bool} (free : Free s 90) (i : Nat)
    (hit : (initialBans (mask s 0 45)).testBit i = true) : s i = false := by
  apply Bool.eq_false_iff.mpr
  intro selected
  have parts := high_bits (word := Boundary.bans (mask s 0 45) 22) (i := i) hit
  have before : 45 ≤ i := parts.1
  have inside : i-45 < 22 := parts.2.1
  have on : s (45+(i-45)) = true := by
    rw [Nat.add_sub_of_le before]
    exact selected
  have clear := Boundary.bans_clear free inside on 22
  exact Bool.noConfusion (parts.2.2.symm.trans clear)

def continuation (weight : Nat → Nat → Nat → Nat) (rows : Nat → List (ForwardCapped.Rule 90))
    (left : Nat) : Bool := classify weight (fun _ => false) rows 45 45 left (initialBans left) 0 20

theorem continuation_sound {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 21)
    {weight : Nat → Nat → Nat → Nat} (valid : ValidScore 90 weight)
    (rows : Nat → List (ForwardCapped.Rule 90))
    (certificate : continuation weight rows (mask s 0 45) = true) : count s 0 90 ≤ 40 := by
  apply Nat.le_of_not_lt
  intro large
  have sum : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  obtain ⟨t,number,sub⟩ := thin s 45 45 20 (by omega)
  let u := fun i => if i < 45 then s i else t i
  have retained {i : Nat} (on : u i = true) : s i = true := by
    by_cases early : i < 45
    · simpa only [u,if_pos early] using on
    · exact sub i (by simpa only [u,if_neg early] using on)
  have legal : Free u 90 := by
    intro a d pos room x y z v
    exact free a d pos room (retained x) (retained y) (retained z) (retained v)
  have tail : count u 45 45 = 20 := by
    rw [←number]
    apply count_agree
    intro i lo _
    simp only [u,if_neg (by omega : ¬i < 45)]
  have past (i : Nat) (selected : (mask s 0 45).testBit i = true) : u i = true := by
    by_cases early : i < 45
    · simpa only [mask_testBit _ 0 45 i early,Nat.zero_add,u,if_pos early] using selected
    · have upper := Erdos142Interval90.TruthColumns.mask_bounded s 0 45
      have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le upper
        (Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega)))
      exact False.elim (Bool.noConfusion (selected.symm.trans off))
  have empty (i : Nat) (hit : (initialBans (mask s 0 45)).testBit i = true) : u i = false := by
    apply Bool.eq_false_iff.mpr
    intro present
    exact Bool.noConfusion ((retained present).symm.trans (initial_absent free i hit))
  have impossible := AvailabilityCatalogue.complete rows legal (valid u legal)
    45 45 (mask s 0 45) (initialBans (mask s 0 45)) 0 20 (by decide) past empty tail.symm certificate
  exact Bool.noConfusion impossible

def Segment (lo hi : Nat) : Prop := ∀ {s : Nat → Bool}, Free s 90 → count s 0 45 = 21 →
  lo ≤ mask s 0 12 → mask s 0 12 < hi → count s 0 90 ≤ 40

theorem combine {lo mid hi : Nat} (a : Segment lo mid) (b : Segment mid hi) : Segment lo hi := by
  intro s free size first last
  by_cases left : mask s 0 12 < mid
  · exact a free size first left
  · exact b free size (by omega) last

theorem singleton {key need ban : Nat} {front back : Nat → Nat → Nat → Nat}
    (v : ValidScore 45 front) (u : ValidScore 90 back)
    (leftRows : Nat → List (ForwardCapped.Rule 45)) (rightRows : Nat → List (ForwardCapped.Rule 90))
    (small : key < 4096) (balance : count key.testBit 0 12 + need = 21)
    (blocked : PrefixCatalogue.bans leftRows key 12 = ban)
    (checked : classify front (continuation back rightRows) leftRows 33 12 key ban key need = true) :
    Segment key (key+1) := by
  intro s free size first last
  have origin : mask s 0 12 = key := by omega
  have half : Free s 45 := by
    intro a d pos room x y z v'
    exact free a d pos (by omega) x y z v'
  apply continuation_sound free size u rightRows
  apply accept_prefix (needed := need) (remaining := 33) (accept := continuation back rightRows)
    v leftRows (by decide) small balance ?_ half origin size
  rw [blocked]
  exact checked

theorem obstructed {key a d : Nat} (positive : 0<d) (fits : a+3*d<12)
    (bits : key.testBit a = true ∧ key.testBit (a+d) = true ∧
      key.testBit (a+2*d) = true ∧ key.testBit (a+3*d) = true) : Segment key (key+1) := by
  intro s free size lo hi
  have half : Free s 45 := by
    intro x e p r h0 h1 h2 h3
    exact free x e p (by omega) h0 h1 h2 h3
  have empty := RangedCatalogue.obstructed (width := 45) (depth := 12) (population := 21)
    (key := key) (by decide) positive fits bits s half size lo hi
  exact False.elim (List.not_mem_nil empty)

theorem upper (all : Segment 0 4096) {s : Nat → Bool} (free : Free s 90)
    (size : count s 0 45 = 21) : count s 0 90 ≤ 40 :=
  all free size (Nat.zero_le _) (Erdos142Interval90.TruthColumns.mask_bounded s 0 12)

end Erdos142Interval90.Fibre21
