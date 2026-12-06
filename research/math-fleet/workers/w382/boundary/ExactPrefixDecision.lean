import ExactPrefixCapacity

namespace Erdos142Interval90.Boundary.ExactPrefix
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema FourTermInterval.GroupedMask

def rows (width : Nat) : List (Nat × Nat) :=
  (List.range ((width-1)/3)).flatMap fun offset =>
    let d := offset+1
    (List.range (width-3*d)).map fun a => (a,d)

def occupied (word : Nat) (r : Nat × Nat) : Bool :=
  word.testBit r.1 && word.testBit (r.1+r.2) &&
  word.testBit (r.1+2*r.2) && word.testBit (r.1+3*r.2)

/-- Each branch deletes a point of a physically increasing progression.
Fuel bounds evaluation time for rejected tests. Every accepted test is sound. -/
def verify (width : Nat) : Nat → Nat → Nat → Bool
  | 0, word, b => decide (count word.testBit 0 width ≤ b)
  | fuel+1, word, b =>
    if count word.testBit 0 width ≤ b then true else
      match (rows width).find? (occupied word) with
      | none => false
      | some (a,d) =>
        decide (0 < d ∧ a+3*d < width) &&
        (verify width fuel (word ^^^ 2^a) b &&
        (verify width fuel (word ^^^ 2^(a+d)) b &&
        (verify width fuel (word ^^^ 2^(a+2*d)) b &&
         verify width fuel (word ^^^ 2^(a+3*d)) b)))

theorem verify_sound {width fuel word b : Nat} (verified : verify width fuel word b = true) :
    Local width word b := by
  induction fuel generalizing word with
  | zero => exact by_population (of_decide_eq_true verified)
  | succ fuel ih =>
    by_cases easy : count word.testBit 0 width ≤ b
    · exact by_population easy
    · simp only [verify,if_neg easy] at verified
      cases found : (rows width).find? (occupied word) with
      | none => simp [found] at verified
      | some pair =>
        obtain ⟨a,d⟩ := pair
        rw [found] at verified
        simp only [Bool.and_eq_true,decide_eq_true_eq] at verified
        obtain ⟨⟨pos,inside⟩,one,two,three,four⟩ := verified
        exact by_progression pos inside (ih (word := word ^^^ 2^a) one)
          (ih (word := word ^^^ 2^(a+d)) two) (ih (word := word ^^^ 2^(a+2*d)) three)
          (ih (word := word ^^^ 2^(a+3*d)) four)

def acceptsCut (cap : Nat → Nat) (limit cut left : Nat) : Bool :=
  decide (cut ≤ 45 ∧ cap (45-cut) ≤ limit) &&
    verify 45 cut (block (availability left) 0 cut) (limit-cap (45-cut))

theorem cut_upper {s : Nat → Bool} {cs : List Nat} {limit cut : Nat}
    (known : CapsValid cs) (free : Free s 90)
    (confirmed : acceptsCut (bound cs) limit cut (mask s 0 45) = true) :
    count s 0 90 ≤ count s 0 45 + limit := by
  obtain ⟨range,valid⟩ := Bool.and_eq_true_iff.mp confirmed
  obtain ⟨length,room⟩ := of_decide_eq_true range
  exact upper known free length (verify_sound valid) (by omega)

theorem any_cut_upper {s : Nat → Bool} {cs : List Nat} {limit : Nat} (cuts : List Nat)
    (known : CapsValid cs) (free : Free s 90)
    (hit : cuts.any (fun j => acceptsCut (bound cs) limit j (mask s 0 45)) = true) :
    count s 0 90 ≤ count s 0 45 + limit := by
  obtain ⟨_,_,checked⟩ := List.any_eq_true.mp hit
  exact cut_upper known free checked

theorem count_from_mask {s : Nat → Bool} {n w k : Nat} (origin : mask s 0 n = w)
    (fixed : count w.testBit 0 n = k) : count s 0 n = k := by
  calc
    count s 0 n = count w.testBit 0 n := by
      apply GroupedMask.count_agree
      intro i _ within
      have bit := mask_testBit s 0 n i (by omega)
      rw [origin,Nat.zero_add] at bit
      exact bit.symm
    _ = k := fixed

end Erdos142Interval90.Boundary.ExactPrefix
