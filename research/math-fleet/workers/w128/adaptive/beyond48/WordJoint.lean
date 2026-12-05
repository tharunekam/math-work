import WordSearch
import WordReachSound
import Classification46

namespace FourTermInterval.DensitySweep
def wordAny (reach : Nat → Nat → Bool) (accept : Nat → Bool) :
    Nat → Nat → Bool → Nat → Nat → Nat → Bool
  | _, _, _, _, prior, 0 => accept prior
  | 0, _, _, _, _, _+1 => false
  | fuel+1, i, fresh, available, prior, k+1 =>
    if k≤fuel ∧ (fresh=false ∨ reach available (k+1)=true) then
      if available.testBit i then
        let next := removeIndex available i
        let known := prior ||| 2^i
        wordAny reach accept fuel (i+1) true (clearWord next (forbiddenWord known 29)) known k ||
        wordAny reach accept fuel (i+1) false next prior (k+1)
      else wordAny reach accept fuel (i+1) false available prior (k+1)
    else false

theorem wordAny_complete {s : Nat → Bool} (free : Free s 90)
    (reach : Nat → Nat → Bool) (sound : ReachSound reach s)
    (accept : Nat → Bool) (accepted : ∀ word, KnownWord s word → accept word=true)
    (fuel start : Nat) (fresh : Bool) (available prior need : Nat)
    (inside : 45≤start ∧ start+fuel≤90) (known : KnownWord s prior)
    (live : ∀ i, start≤i → i<start+fuel → s i=true → available.testBit i=true)
    (enough : need≤count s start fuel) : wordAny reach accept fuel start fresh available prior need = true := by
  induction fuel generalizing start fresh available prior need with
  | zero =>
    have eq : need=0 := by simpa [count] using enough
    subst need; exact accepted prior known
  | succ fuel ih =>
    cases need with
    | zero => exact accepted prior known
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
        clearWord_keeps (live i (by omega) (by omega) selected) (Nat.testBit_two_pow_of_ne (by omega))
      simp only [wordAny,if_pos permit]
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


def liftLeft (s : Nat → Bool) (i : Nat) : Bool := decide (45≤i) && s (i-45)

private theorem liftCount (s : Nat → Bool) (a n : Nat) :
    count (liftLeft s) (45+a) n = count s a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have val : liftLeft s (45+a) = s a := by simp [liftLeft]
    simp only [count,val]
    rw [show 45+a+1=45+(a+1) by omega,ih]

private theorem liftFree {s : Nat → Bool} (free : Free s 90) : Free (liftLeft s) 90 := by
  intro a d hd hend v0 v1 v2 v3
  simp only [liftLeft,Bool.and_eq_true,decide_eq_true_eq] at v0 v1 v2 v3
  have alo := v0.1
  apply free (a-45) d hd (by omega) v0.2
  · simpa only [show a+d-45=a-45+d by omega] using v1.2
  · simpa only [show a+2*d-45=a-45+2*d by omega] using v2.2
  · simpa only [show a+3*d-45=a-45+3*d by omega] using v3.2

private theorem unliftKnown {s : Nat → Bool} {m : Nat} (known : KnownWord (liftLeft s) m) :
    KnownWord s (m >>> 45) := by
  intro i hi
  simp only [Nat.testBit_shiftRight] at hi
  have selected := known _ hi
  simp only [liftLeft,Bool.and_eq_true,decide_eq_true_eq] at selected
  simpa using selected.2

private theorem initialBit {i : Nat} (lo : 45≤i) (hi : i<90) : rightWord.testBit i := by
  simp only [rightWord,Nat.testBit_shiftLeft,decide_eq_true lo,Bool.true_and,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

def wordJointCheck (k b : Nat) : Bool :=
  !wordAny Word.canReach (fun m => !rejectWord Word.canReach (m >>> 45) b)
    45 45 true rightWord 0 k

theorem wordJointCheck_sound {s : Nat → Bool} (free : Free s 90) (k b : Nat)
    (left : k≤count s 0 45) (pass : wordJointCheck k b=true) : count s 45 45 ≤ b := by
  by_cases fit : count s 45 45 ≤ b
  · exact fit
  have rank {v : Nat → Bool} (f : Free v 90) : ReachSound Word.canReach v :=
    fun avail need xs nd inside enough => Word.canReach_sound avail need f xs nd inside enough
  have every (m : Nat) (known : KnownWord (liftLeft s) m) : (!rejectWord Word.canReach (m >>> 45) b) = true := by
    cases h : rejectWord Word.canReach (m >>> 45) b with
    | false => rfl
    | true => exact False.elim (fit (rejectWord_sound free _ (rank free) _ _ (unliftKnown known) h))
  have lifted := liftFree free
  have cap : k≤count (liftLeft s) 45 45 := by
    calc k ≤ count s 0 45 := left
         _ = count (liftLeft s) (45+0) 45 := (liftCount s 0 45).symm
  have ok := wordAny_complete lifted Word.canReach (rank lifted) _ every 45 45 true rightWord 0 k
    (by decide) (by intro i hi; simp at hi) (fun i lo hi _ => initialBit lo hi) cap
  simp [wordJointCheck,ok] at pass

theorem upper_of_word_replays (bound : ∀ {s : Nat → Bool}, Free s 45 → count s 0 45 ≤ 24)
    (h21 : wordJointCheck 21 19=true) (h22 : wordJointCheck 22 18=true)
    (h23 : wordJointCheck 23 17=true) (h24 : wordJointCheck 24 16=true)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 := by
  apply AffineCover.Classification46.densitySweep bound (s := s) _ _ _ _ free
  · exact fun f n => wordJointCheck_sound f 21 19 (by omega) h21
  · exact fun f n => wordJointCheck_sound f 22 18 (by omega) h22
  · exact fun f n => wordJointCheck_sound f 23 17 (by omega) h23
  · exact fun f n => wordJointCheck_sound f 24 16 (by omega) h24

#print axioms wordJointCheck_sound
#print axioms upper_of_word_replays
end FourTermInterval.DensitySweep
