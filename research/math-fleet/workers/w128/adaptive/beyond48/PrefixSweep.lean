import SweepCovers
import Classification46

namespace FourTermInterval.DensitySweep

/-- Enumerate the ordered subchoices which can still reach the required cardinality.
A terminal leaf certifies all compatible suffixes of the selected prefix. -/
def allPrefixes (leaf : List Nat → Bool) : Nat → List Nat → List Nat → Nat → Bool
  | _, _, prior, 0 => leaf prior
  | 0, _, _, _+1 => true
  | _+1, [], _, _+1 => true
  | fuel+1, c::rest, prior, k+1 =>
    if k+1 ≤ (c::rest).length then
      allPrefixes leaf fuel (rest.filter (keepAfter prior c)) (c::prior) k &&
      allPrefixes leaf fuel rest prior (k+1)
    else true

theorem allPrefixes_sound {s : Nat → Bool} {n : Nat} (free : Free s n) (result : Prop)
    (leaf : List Nat → Bool)
    (leaf_sound : ∀ prior : List Nat, (∀ i∈prior,s i = true) → leaf prior = true → result)
    (fuel : Nat) (xs prior : List Nat) (need : Nat) (remaining : xs.length ≤ fuel)
    (inside : ∀ i∈xs,i<n) (known : ∀ i∈prior,s i = true)
    (enough : need ≤ xs.countP s) (checked : allPrefixes leaf fuel xs prior need = true) : result := by
  induction fuel generalizing xs prior need with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    have en : need=0 := by simpa only [List.countP_nil, Nat.le_zero] using enough
    subst need
    exact leaf_sound prior known checked
  | succ fuel ih =>
    cases need with
    | zero => exact leaf_sound prior known checked
    | succ k =>
      cases xs with
      | nil => simp at enough
      | cons c rest =>
        have room : k+1 ≤ (c::rest).length := Nat.le_trans enough List.countP_le_length
        simp only [allPrefixes,if_pos room,Bool.and_eq_true] at checked
        have available : rest.length ≤ fuel := by simpa using remaining
        have location : ∀ i ∈ rest, i<n := fun i hi => inside i (List.mem_cons_of_mem c hi)
        cases ch : s c with
        | false =>
          exact ih rest prior (k+1) available location known (by simpa [ch] using enough) checked.2
        | true =>
          let good := keepAfter prior c
          have retained : (rest.filter good).countP s = rest.countP s :=
            count_survives s good rest (fun i hi hs => keepAfter_of_free free prior known ch hs (location i hi))
          apply ih (rest.filter good) (c::prior) k (Nat.le_trans (List.length_filter_le _ _) available)
            (fun i hi => location i (List.mem_filter.mp hi).1) (by simpa [ch] using known) _ checked.1
          rw [retained]
          simp [ch] at enough
          omega

def jointCheck (k b : Nat) : Bool :=
  allPrefixes (fun prior => !search (partitionBound covers) 45 true
    ((List.range' 45 45).filter (allowed prior)) prior (b+1)) 45 (List.range' 0 45) [] k

theorem jointCheck_sound (table : AffineRankSound) {s : Nat → Bool} (free : Free s 90)
    (k b : Nat) (many : k ≤ count s 0 45) (checked : jointCheck k b = true) :
    count s 45 45 ≤ b := by
  apply allPrefixes_sound free (count s 45 45 ≤ b) _
    (fun prior known h => checkedSuffix table free prior known b (by simpa using h)) 45
    (List.range' 0 45) [] k (by decide) _ (by simp) _ checked
  · intro i hi
    have hp := List.mem_range'_1.mp hi
    omega
  · rwa [count_range]

/-- Four finite Boolean replays, the rank table, and the length-45 bound compose
to the exact upper-40 theorem for arbitrary Boolean selectors. -/
theorem fromJointChecks (table : AffineRankSound)
    (width45 : ∀ {v : Nat → Bool}, Free v 45 → count v 0 45 ≤ 24)
    (h21 : jointCheck 21 19 = true) (h22 : jointCheck 22 18 = true)
    (h23 : jointCheck 23 17 = true) (h24 : jointCheck 24 16 = true)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 := by
  apply AffineCover.Classification46.densitySweep width45 (s := s) _ _ _ _ free
  · exact fun hv hk => jointCheck_sound table hv 21 19 (by omega) h21
  · exact fun hv hk => jointCheck_sound table hv 22 18 (by omega) h22
  · exact fun hv hk => jointCheck_sound table hv 23 17 (by omega) h23
  · exact fun hv hk => jointCheck_sound table hv 24 16 (by omega) h24

#print axioms jointCheck_sound
#print axioms fromJointChecks
end FourTermInterval.DensitySweep
