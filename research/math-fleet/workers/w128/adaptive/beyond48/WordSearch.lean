import WordForbidden
import SuffixSearch

namespace FourTermInterval.DensitySweep

abbrev ReachSound (reach : Nat → Nat → Bool) (s : Nat → Bool) :=
  ∀ (available need : Nat) (xs : List Nat), xs.Nodup →
    (∀ i∈xs,45≤i ∧ i<90 ∧ available.testBit i=true) →
    need≤xs.countP s → reach available need=true

def removeIndex (available i : Nat) := clearWord available (2^i)

private theorem remove_keeps {available i x : Nat} (present : available.testBit x=true) (other : i≠x) :
    (removeIndex available i).testBit x=true :=
  clearWord_keeps present (Nat.testBit_two_pow_of_ne other)

def wordSearch (reach : Nat → Nat → Bool) :
    Nat → Nat → Bool → Nat → Nat → Nat → Bool
  | _, _, _, _, _, 0 => true
  | 0, _, _, _, _, _+1 => false
  | fuel+1, i, fresh, available, prior, k+1 =>
    if k≤fuel ∧ (fresh=false ∨ reach available (k+1)=true) then
      if available.testBit i then
        let next := removeIndex available i
        let known := prior ||| 2^i
        wordSearch reach fuel (i+1) true (clearWord next (forbiddenWord known 29)) known k ||
        wordSearch reach fuel (i+1) false next prior (k+1)
      else wordSearch reach fuel (i+1) false available prior (k+1)
    else false

theorem wordSearch_complete {s : Nat → Bool} (free : Free s 90)
    (reach : Nat → Nat → Bool) (sound : ReachSound reach s)
    (fuel start : Nat) (fresh : Bool) (available prior need : Nat)
    (inside : 45≤start ∧ start+fuel≤90) (known : KnownWord s prior)
    (live : ∀ i, start≤i → i<start+fuel → s i=true → available.testBit i=true)
    (enough : need≤count s start fuel) : wordSearch reach fuel start fresh available prior need = true := by
  induction fuel generalizing start fresh available prior need with
  | zero =>
    have eq : need=0 := by simpa [count] using enough
    subst need; rfl
  | succ fuel ih =>
    cases need with
    | zero => rfl
    | succ k =>
      let loc := List.range' start (fuel+1)
      let xs := loc.filter available.testBit
      have rng : ∀ i∈loc,start≤i ∧ i<start+(fuel+1) := fun i hi => List.mem_range'_1.mp hi
      have same : xs.countP s = count s start (fuel+1) := by
        rw [← count_range]
        exact count_survives s available.testBit loc (fun i hi hs => live i (rng i hi).1 (rng i hi).2 hs)
      have good : ∀ i∈xs,45≤i ∧ i<90 ∧ available.testBit i=true := by
        intro i hi
        obtain ⟨mem,bit⟩ := List.mem_filter.mp hi
        have h := rng i mem
        exact ⟨by omega,by omega,bit⟩
      have nd : loc.Nodup := List.nodup_range' 1
      have checked := sound available (k+1) xs (List.filter_sublist.nodup nd) good (by omega)
      have len := count_le s start (fuel+1)
      have permit : k≤fuel ∧ (fresh=false ∨ reach available (k+1)=true) := ⟨by omega,Or.inr checked⟩
      have nextRange : 45≤start+1 ∧ start+1+fuel≤90 := by omega
      have tailLive (i : Nat) (lo : start+1≤i) (hi : i<start+1+fuel) (selected : s i=true) :
          (removeIndex available start).testBit i=true :=
        remove_keeps (live i (by omega) (by omega) selected) (by omega)
      simp only [wordSearch,if_pos permit]
      cases present : available.testBit start with
      | false =>
        have off : s start=false := by
          apply Bool.eq_false_iff.mpr
          intro sel
          exact Bool.noConfusion ((live start (Nat.le_refl _) (by omega) sel).symm.trans present)
        simp only [Bool.false_eq_true,if_false]
        apply ih (start+1) false available prior (k+1) nextRange known
        · exact fun i lo hi sel => live i (by omega) (by omega) sel
        · simpa [count,off] using enough
      | true =>
        simp only [if_true,Bool.or_eq_true]
        cases bit : s start with
        | false =>
          right
          exact ih (start+1) false _ prior (k+1) nextRange known tailLive (by simpa [count,bit] using enough)
        | true =>
          left
          have extra := known_add known bit
          apply ih (start+1) true _ _ k nextRange extra
          · intro i lo hi sel
            exact allowedWord_keeps free extra (by omega) sel (tailLive i lo hi sel) 29
          · simp [count,bit] at enough
            omega

def rightWord : Nat := (2^45-1) <<< 45

private theorem right_active {i : Nat} (lo : 45≤i) (hi : i<90) : rightWord.testBit i=true := by
  simp only [rightWord,Nat.testBit_shiftLeft,decide_eq_true lo,Bool.true_and,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

def rejectWord (reach : Nat → Nat → Bool) (m b : Nat) :=
  !wordSearch reach 45 45 true (clearWord rightWord (forbiddenWord m 22)) m (b+1)

theorem rejectWord_sound {s : Nat → Bool} (free : Free s 90)
    (reach : Nat → Nat → Bool) (sound : ReachSound reach s) (m b : Nat) (known : KnownWord s m)
    (reject : rejectWord reach m b=true) : count s 45 45 ≤ b := by
  by_cases enough : b+1≤count s 45 45
  · have pass := wordSearch_complete free reach sound 45 45 true _ m (b+1) (by decide) known
      (fun i lo hi sel => allowedWord_keeps free known hi sel (right_active lo hi) 22) enough
    simp [rejectWord,pass] at reject
  · omega

#print axioms wordSearch_complete
#print axioms rejectWord_sound
end FourTermInterval.DensitySweep
