import FixedFringe
import PackedFree

namespace Erdos142Interval90.FringeCover
open FourTermInterval FourTermInterval.Extrema FourTermInterval.MaskCapacity

/-- Each internal node names a progression. A branch removes one of its
possible low sites. A fixed high site needs no branch. -/
inductive Tree where
  | leaf
  | row (a d : Nat) (p q r s : Tree)

def whenLow (width fixed available j : Nat) (checked : Bool) :=
  if j < width then available.testBit j && checked else fixed.testBit j

def Tree.check : Tree → Nat → Nat → Nat → Nat → Bool
  | .leaf, width, _, available, b => decide (count available.testBit 0 width ≤ b)
  | .row a d t0 t1 t2 t3, width, fixed, v, b =>
    decide (0 < d ∧ a+3*d < 90) &&
    whenLow width fixed v a (t0.check width fixed (v ^^^ 2^a) b) &&
    whenLow width fixed v (a+d) (t1.check width fixed (v ^^^ 2^(a+d)) b) &&
    whenLow width fixed v (a+2*d) (t2.check width fixed (v ^^^ 2^(a+2*d)) b) &&
    whenLow width fixed v (a+3*d) (t3.check width fixed (v ^^^ 2^(a+3*d)) b)

def Supported (s : Nat → Bool) (width available : Nat) :=
  ∀ i < width, s i = true → available.testBit i = true

theorem Tree.sound {s : Nat → Bool} (free : Free s 90) (width fixed b : Nat)
    (present : ∀ j < 90, fixed.testBit j = true → s j = true)
    (tree : Tree) (available : Nat) (sub : Supported s width available)
    (ok : tree.check width fixed available b = true) : count s 0 width ≤ b := by
  induction tree generalizing available with
  | leaf =>
    exact Nat.le_trans (count_le_on 0 width (fun i _ hi on => sub i (by omega) on)) (of_decide_eq_true ok)
  | row a d t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    obtain ⟨⟨⟨⟨⟨pos,room⟩,h0⟩,h1⟩,h2⟩,h3⟩ := by
      simpa only [Tree.check,Bool.and_eq_true,decide_eq_true_eq] using ok
    apply Nat.le_of_not_lt
    intro large
    have site (j : Nat) (hj : j < 90) (child : Tree)
        (ih : ∀ v, Supported s width v → child.check width fixed v b = true → count s 0 width ≤ b)
        (checked : whenLow width fixed available j (child.check width fixed (available ^^^ 2^j) b) = true) :
        s j = true := by
      by_cases low : j < width
      · have both := Bool.and_eq_true_iff.mp (by simpa only [whenLow,if_pos low] using checked)
        cases val : s j with
        | true => rfl
        | false =>
          have reduced : Supported s width (available ^^^ 2^j) := by
            intro i hi on
            have diff : j ≠ i := by
              intro equal
              subst i
              exact Bool.noConfusion (val.symm.trans on)
            rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne diff,sub i hi on]
            decide
          exact False.elim ((Nat.not_lt_of_ge (ih _ reduced both.2)) large)
      · exact present j hj (by simpa only [whenLow,if_neg low] using checked)
    exact free a d pos room (site _ (by omega) t0 ih0 h0) (site _ (by omega) t1 ih1 h1)
      (site _ (by omega) t2 ih2 h2) (site _ room t3 ih3 h3)

def availability (width fixed available : Nat) (reason : Nat → Nat) : Bool :=
  (List.range width).all (fun j => available.testBit j || FixedFringe.triple fixed j (reason j))

theorem bound {s : Nat → Bool} (free : Free s 90) (width fixed available b : Nat)
    (reason : Nat → Nat) (tree : Tree) (present : ∀ j < 90, fixed.testBit j = true → s j = true)
    (support : availability width fixed available reason = true)
    (checked : tree.check width fixed available b = true) : count s 0 width ≤ b := by
  apply tree.sound free width fixed b present available _ checked
  intro j inside on
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp support j (List.mem_range.mpr inside)) with hit | forced
  · exact hit
  · exact False.elim (Bool.noConfusion (on.symm.trans (FixedFringe.omitted free present forced)))


open Erdos142Interval90.TruthColumns

/-- A prefix catalogue with a physical 45-site word in positions 23 to 67. -/
structure Case where
  word : Nat
  allowed : Nat
  reason : Nat → Nat
  proof : Tree

def Case.ok (b : Nat) (c : Case) :=
  availability 23 (append 0 c.word 23) c.allowed c.reason &&
    c.proof.check 23 (append 0 c.word 23) c.allowed b

theorem family {s : Nat → Bool} (free : Free s 90) {entries : List Case} {b : Nat}
    (checked : entries.all (Case.ok b) = true) (member : mask s 23 45 ∈ entries.map Case.word) :
    count s 0 23 ≤ b := by
  obtain ⟨c,mem,word⟩ := List.mem_map.mp member
  have cert := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked c mem)
  apply bound free 23 (append 0 c.word 23) c.allowed b c.reason c.proof _ cert.1 cert.2
  intro j room selected
  by_cases early : j < 23
  · simp only [append_get,if_pos early,Nat.zero_testBit,Bool.false_eq_true] at selected
  · have site : c.word.testBit (j-23) = true := by
      simpa only [append_get,if_neg early] using selected
    rw [word] at site
    by_cases inner : j-23 < 45
    · rw [mask_testBit s 23 45 _ inner] at site
      simpa only [show 23+(j-23)=j by omega] using site
    · have lower := Nat.ge_two_pow_of_testBit site
      have grow := Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ j-23 by omega)
      have upper := mask_bounded s 23 45
      omega


structure Extremum where
  input : Case
  maximum : Nat
  witness : Nat

def Extremum.check (top : Nat) (r : Extremum) :=
  r.input.ok r.maximum && decide (r.maximum ≤ top) && PackedFree.check 90 r.witness &&
    decide (mask r.witness.testBit 23 45 = r.input.word) &&
    decide (count r.witness.testBit 0 23 = r.maximum)

/-- Each certified physical high word both attains and bounds its stated maximum. -/
theorem exact_for {entries : List Extremum} {top : Nat} (checked : entries.all (Extremum.check top) = true)
    {r : Extremum} (member : r ∈ entries) :
    r.maximum ≤ top ∧
    (∀ s : Nat → Bool, Free s 90 → mask s 23 45 = r.input.word → count s 0 23 ≤ r.maximum) ∧
    ∃ s : Nat → Bool, Free s 90 ∧ mask s 23 45 = r.input.word ∧ count s 0 23 = r.maximum := by
  have good := List.all_eq_true.mp checked r member
  obtain ⟨⟨⟨⟨boundOK,cap⟩,legal⟩,word⟩,size⟩ := by
    simpa only [Extremum.check,Bool.and_eq_true,decide_eq_true_eq] using good
  refine ⟨cap, ?_, r.witness.testBit, PackedFree.sound 90 r.witness legal, word, size⟩
  intro s free same
  apply family (entries := [r.input]) free
  · simpa using boundOK
  · simp [same]

end Erdos142Interval90.FringeCover
