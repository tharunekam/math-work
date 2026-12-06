import ExtremalTail

namespace Erdos142Interval90.Boundary.MixedTail
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped FourTermInterval.GroupedMask

def Bounded (tail allowedWord b : Nat) : Prop := ∀ u : Nat → Bool, Free u 45 →
  mask (fun i => u (22+i)) 0 23 = tail →
  (∀ i < 22, u i = true → allowedWord.testBit i = true) → count u 0 22 ≤ b

def Reason (tail m b i : Nat) : Prop :=
  if i < 22 then Bounded tail (m ^^^ 2^i) b else tail.testBit (i-22) = true

theorem cardinal {tail m b : Nat} (bound : count m.testBit 0 22 ≤ b) : Bounded tail m b := by
  intro u _ _ included
  exact Nat.le_trans (MaskCapacity.count_le_on 0 22 (fun i _ hi => included i (by omega))) bound

private theorem still_supported {u : Nat → Bool} {m i : Nat}
    (off : u i = false) (included : ∀ j < 22, u j = true → m.testBit j = true) :
    ∀ j < 22, u j = true → (m ^^^ 2^i).testBit j = true := by
  intro j inside on
  have distinct : i ≠ j := by
    intro same
    subst j
    exact Bool.noConfusion (off.symm.trans on)
  rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne distinct, included j inside on] <;> decide

set_option maxHeartbeats 1400000 in
theorem progression {tail m b a d : Nat} (positive : 0 < d) (room : a+3*d < 45)
    (s0 : Reason tail m b a) (s1 : Reason tail m b (a+d))
    (s2 : Reason tail m b (a+2*d)) (s3 : Reason tail m b (a+3*d)) : Bounded tail m b := by
  intro u free origin included
  by_cases many : count u 0 22 ≤ b
  · exact many
  apply False.elim
  have chosen (i : Nat) (hi : i < 45) (why : Reason tail m b i) : u i = true := by
    by_cases before : i < 22
    · have child : Bounded tail (m ^^^ 2^i) b := by simpa only [Reason,if_pos before] using why
      cases h : u i with
      | true => rfl
      | false => exact False.elim (many (child u free origin (still_supported h included)))
    · have bit : tail.testBit (i-22) = true := by simpa only [Reason,if_neg before] using why
      have actual := mask_testBit (fun j => u (22+j)) 0 23 (i-22) (by omega)
      rw [origin] at actual
      simpa only [Nat.zero_add,show 22+(i-22)=i by omega] using actual.symm.trans bit
  exact free a d positive room (chosen _ (by omega) s0) (chosen _ (by omega) s1)
    (chosen _ (by omega) s2) (chosen _ room s3)

def earlyCount (r : Nat × Nat) : Nat :=
  ((List.range 4).filter (fun i => decide (r.1+i*r.2 < 22))).length

def order : List (Nat × Nat) :=
  (List.range 4).flatMap fun off => (ExactPrefix.rows 45).filter (fun r => decide (earlyCount r = off+1))

def next (tail : Nat) (tryChild : Nat → Bool) (i : Nat) : Bool :=
  if i < 22 then tryChild i else tail.testBit (i-22)

def verify (tail : Nat) : Nat → Nat → Nat → Bool
  | 0, m, b => decide (count m.testBit 0 22 ≤ b)
  | fuel+1, m, b =>
    if count m.testBit 0 22 ≤ b then true else
      match order.find? (ExactPrefix.occupied (m ||| (tail <<< 22))) with
      | none => false
      | some (a,d) =>
        let check := next tail (fun i => verify tail fuel (m ^^^ 2^i) b)
        decide (0 < d ∧ a+3*d < 45) && (check a && (check (a+d) && (check (a+2*d) && check (a+3*d))))

theorem verify_sound {tail fuel m b : Nat} (ok : verify tail fuel m b = true) : Bounded tail m b := by
  induction fuel generalizing m with
  | zero => exact cardinal (of_decide_eq_true ok)
  | succ fuel ih =>
    by_cases small : count m.testBit 0 22 ≤ b
    · exact cardinal small
    · simp only [verify,if_neg small] at ok
      cases hit : order.find? (ExactPrefix.occupied (m ||| (tail <<< 22))) with
      | none => simp [hit] at ok
      | some pair =>
        obtain ⟨a,d⟩ := pair
        rw [hit] at ok
        simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨positive,inside⟩,h0,h1,h2,h3⟩ := ok
        have reason (j : Nat) (checked : next tail (fun i => verify tail fuel (m ^^^ 2^i) b) j = true) :
            Reason tail m b j := by
          by_cases early : j < 22
          · apply (show Bounded tail (m ^^^ 2^j) b → Reason tail m b j by simp [Reason,early])
            apply ih (m := m ^^^ 2^j)
            simpa only [next,if_pos early] using checked
          · simpa only [Reason,next,if_neg early] using checked
        exact progression positive inside (reason _ h0) (reason _ h1) (reason _ h2) (reason _ h3)

def checks (targets : List Nat) (available b : Nat) : Bool :=
  targets.all fun tail => verify tail 22 available b

theorem gallery {available b : Nat} (targets : List Nat) (terms : checks targets available b = true)
    {tail : Nat} (member : tail ∈ targets) : Bounded tail available b :=
  verify_sound (List.all_eq_true.mp terms tail member)

theorem paired_bound {s : Nat → Bool} {cs : List Nat} {k : Nat}
    (known : CapsValid cs) (height : bound cs 23 ≤ 14) (free : Free s 90) (pos : 0 < k)
    (front : Local 22 (allowed (mask s 0 45)) k)
    (all : checks Erdos142Interval90.QuarterCatalogue.targets (allowed (mask s 0 45)) (k-1) = true) :
    count s 0 90 ≤ count s 0 45 + (k+13) := by
  let u := fun i => s (45+i)
  let v := fun i => u (22+i)
  have rightFree : Free u 45 := free_translate free (by decide : 45+45≤90)
  have lastFree : Free v 23 := free_translate rightFree (by decide : 22+23≤45)
  have firstFree : Free u 22 := by
    intro a d p lim w x y z
    exact rightFree a d p (by omega) w x y z
  have supported (i : Nat) (hi : i < 22) (on : u i = true) :
      (allowed (mask s 0 45)).testBit i = true := allowed_at free hi on
  have before := front u firstFree supported
  have after := bound_sound known rightFree 22 23 (by decide)
  have countTail : count v 0 23 = count u 22 23 := by simp only [v,count_translate,Nat.add_zero]
  have part : count u 0 45 = count u 0 22 + count u 22 23 := count_append u 0 22 23
  have right : count u 0 45 = count s 45 45 := by simp only [u,count_translate,Nat.add_zero]
  have whole : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  by_cases dense : 14 ≤ count v 0 23
  · have member := Erdos142Interval90.QuarterCatalogue.classified lastFree dense
    have smaller := gallery _ all member u rightFree rfl supported
    omega
  · omega

end Erdos142Interval90.Boundary.MixedTail
