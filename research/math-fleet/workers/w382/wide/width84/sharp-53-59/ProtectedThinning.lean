import ExteriorPartition

namespace Erdos142Interval90.ProtectedThinning
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.SparseMidpoint (Known)
open Erdos142Interval90.InteriorCapacity (sum_blocks)
open Erdos142Interval90.ExteriorPartition (Excluded)

def weight (b : Bool) : Nat := if b then 1 else 0

private theorem head_count (f : Nat → Bool) (a n : Nat) :
    count f a (n+1) = weight (f a) + count f (a+1) n := by
  cases h : f a <;> simp [count, weight, h] <;> omega

private theorem agree_count {f g : Nat → Bool} (a n : Nat)
    (same : ∀ i, a ≤ i → i < a+n → f i = g i) : count f a n = count g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [head_count, head_count, same a (by omega) (by omega),
      ih (a+1) (fun i lo hi => same i (by omega) (by omega))]

/-- Thin just one interval, protecting designated points and preserving every site outside it. -/
theorem choose_interval (s fixed : Nat → Bool) (a n k : Nat)
    (included : ∀ i, fixed i = true → s i = true)
    (lower : count fixed a n ≤ k) (upper : k ≤ count s a n) :
    ∃ t : Nat → Bool, (∀ i, t i = true → s i = true) ∧
      (∀ i, fixed i = true → t i = true) ∧
      (∀ i, i < a ∨ a+n ≤ i → t i = s i) ∧ count t a n = k := by
  induction n generalizing a k with
  | zero =>
    have hk : k = 0 := by simpa [count] using upper
    exact ⟨s, fun _ h => h, included, fun _ _ => rfl, by simp [count,hk]⟩
  | succ n ih =>
    let keep := fixed a || (s a && decide (count s (a+1) n < k))
    have atHead := included a
    have tailBound := count_monotone included (a+1) n
    rw [head_count] at lower upper
    have options :
        (keep = true → s a = true) ∧ (fixed a = true → keep = true) ∧
        count fixed (a+1) n ≤ k-weight keep ∧ k-weight keep ≤ count s (a+1) n ∧
        weight keep + (k-weight keep) = k := by
      by_cases necessary : count s (a+1) n < k <;>
        cases hf : fixed a <;> cases hs : s a <;>
        simp_all [keep,weight] <;> omega
    obtain ⟨u,subset,required,outside,card⟩ :=
      ih (a := a+1) (k := k-weight keep) options.2.2.1 options.2.2.2.1
    let t := fun i => if i = a then keep else u i
    have tail : count t (a+1) n = count u (a+1) n := by
      apply agree_count
      intro i lo _
      simp [t,show i ≠ a by omega]
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · intro i h
      by_cases eq : i = a
      · subst i
        exact options.1 (by simpa [t] using h)
      · exact subset i (by simpa [t,eq] using h)
    · intro i h
      by_cases eq : i = a
      · subst i
        simpa [t] using options.2.1 h
      · simpa [t,eq] using required i h
    · intro i hi
      have ne : i ≠ a := by omega
      simpa [t,ne] using outside i (by omega)
    · rw [head_count,tail,card]
      simpa [t] using options.2.2.2.2

/-- Exact-population exclusions cover both upper population ranges when the required points fit. -/
theorem dominates {l r req off : Nat} (excluded : Excluded l r req off)
    (mandatoryL : count req.testBit 0 45 ≤ l) (mandatoryR : count req.testBit 45 45 ≤ r)
    {s : Nat → Bool} (free : Free s 90) (enoughL : l ≤ count s 0 45)
    (enoughR : r ≤ count s 45 45) (known : Known s 90 req)
    (missing : ∀ i < 90, off.testBit i = true → s i = false) : False := by
  obtain ⟨t,tSubset,tKnown,tOutside,tLeft⟩ :=
    choose_interval s req.testBit 0 45 l (fun i h => (known i h).2) mandatoryL enoughL
  have tRight : count t 45 45 = count s 45 45 :=
    agree_count 45 45 (fun i lo _ => tOutside i (by omega))
  obtain ⟨u,uSubset,uKnown,uOutside,uRight⟩ :=
    choose_interval t req.testBit 45 45 r tKnown mandatoryR (by omega)
  have uLeft : count u 0 45 = count t 0 45 :=
    agree_count 0 45 (fun i _ hi => uOutside i (by omega))
  have subset (i : Nat) (on : u i = true) : s i = true := tSubset i (uSubset i on)
  have uFree : Free u 90 := by
    intro i d hd within p q a b
    exact free i d hd within (subset _ p) (subset _ q) (subset _ a) (subset _ b)
  apply excluded u uFree (uLeft.trans tLeft) uRight (fun i h => ⟨(known i h).1,uKnown i h⟩)
  intro i hi offBit
  exact Bool.eq_false_iff.mpr (fun on => Bool.noConfusion ((missing i hi offBit).symm.trans (subset i on)))

end Erdos142Interval90.ProtectedThinning
