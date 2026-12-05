import FourExcessCharge

namespace Rule30FourExcess

def start (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if penalty (s n) (s (n+1))=0 then start s n else n+1

theorem start_le (s : Nat → Nat) (n : Nat) : start s n≤n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => unfold start; split <;> omega

theorem tail_good (s : Nat → Nat) (n : Nat) :
    ∀ t, start s n≤t → t<n → penalty (s t) (s (t+1))=0 := by
  induction n with
  | zero => intro t _ ht; omega
  | succ n ih =>
    intro t ht last
    unfold start at ht
    split at ht
    · rename_i ok
      by_cases final : t=n
      · simpa [final] using ok
      · exact ih t ht (by omega)
    · omega

theorem bad_time_bound (s : Nat → Nat)
    (duration : ∀ a n, (∀k<n, penalty (s (a+k)) (s (a+k+1))=0) → n≤a+7)
    (n : Nat) : n+8≤16*2^(badCount s n) := by
  have tail (t : Nat) : t≤2*start s t+7 := by
    have le:=start_le s t
    have bound:=duration (start s t) (t-start s t) (by
      intro k hk
      apply tail_good s t (start s t+k) <;> omega)
    omega
  have power (t : Nat) : start s t+8≤8*2^(badCount s t) := by
    induction t with
    | zero => simp [start,badCount]
    | succ t ih =>
      by_cases zero : penalty (s t) (s (t+1))=0
      · simpa [start,badCount,zero] using ih
      · have one : penalty (s t) (s (t+1))=1 := by
          unfold penalty at zero ⊢
          split <;> simp_all
        rw [start,if_neg zero,badCount,one,Nat.pow_succ]
        have edge:=tail t
        omega
  have a:=tail n
  have b:=power n
  omega

theorem duration (x : Nat → Int → Bool)
    (update : ∀ t j, x (t+1) j = FourStrip.rule (x t (j-1)) (x t j) (x t (j+1)))
    (initial : ∀ j : Int, j<0 → x 0 j=false)
    (a n : Nat) (all : ∀k<n, penalty (stateAt (x (a+k))) (stateAt (x (a+k+1)))=0) :
    n≤a+7 := by
  let s:=fun t=>stateAt (x t)
  by_cases empty : n=0
  · omega
  have base : phase (s a)<7 := by
    simpa [s] using (good _ _ (all 0 (by omega))).1
  have periodic (k : Nat) (ok : k≤n) :
      phase (s (a+k))=(phase (s a)+k)%7 := by
    induction k with
    | zero => simpa using (Nat.mod_eq_of_lt base).symm
    | succ k ih =>
      have shift:=(good _ _ (all k (by omega))).2
      change phase (s (a+k+1))=(phase (s (a+k))+1)%7 at shift
      have prev:=ih (by omega)
      rw [prev] at shift
      rw [show a+(k+1)=a+k+1 by omega,shift]
      omega
  apply Rule30SevenWedge.duration_le x update initial a (phase (s a)) n
  intro k hk
  have g:=(good _ _ (all k hk)).1
  have matchBits:=state_bits (x (a+k)) g
  change x (a+k) 0=Rule30SevenWedge.first 0 (phase (s (a+k))) ∧
    x (a+k) 1=Rule30SevenWedge.second 0 (phase (s (a+k))) at matchBits
  rw [periodic k (by omega)] at matchBits
  simpa only [Rule30SevenWedge.first,Rule30SevenWedge.second,Nat.mod_mod] using matchBits

/-- No fixed additive error can absorb the extra white cells in the four
column strip at the actual leftmost seed. The threshold is explicit. -/
theorem unbounded_excess (x : Nat → Int → Bool)
    (update : ∀ t j, x (t+1) j = FourStrip.rule (x t (j-1)) (x t j) (x t (j+1)))
    (initial : ∀ j : Int, j<0 → x 0 j=false)
    (q n : Nat) (large : 16*2^(19*q+309)≤n) :
    11*n+q≤7*FourStrip.whiteCount x 0 n := by
  let st:=fun t=>stateAt (x t)
  have time:=bad_time_bound st (duration x update initial) n
  have charge:=total_charge x update n
  change badCount st n+209*n≤133*FourStrip.whiteCount x 0 n+309 at charge
  by_contra h
  have upper : badCount st n≤19*q+309 := by omega
  have p : 2^(badCount st n)≤2^(19*q+309) := Nat.pow_le_pow_right (by decide) upper
  omega

end Rule30FourExcess
#print axioms Rule30FourExcess.bad_time_bound
#print axioms Rule30FourExcess.duration
#print axioms Rule30FourExcess.unbounded_excess
