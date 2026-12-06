import W51EvenWallCheck
import W51ForcedHalf

/-! Decode one lane of the bit-parallel width certificate.  The same
three-column sweep runs backwards on vertical histories and forwards on
horizontal rows because Rule 30 is left-permutive. -/
namespace W51.EvenWallSound

open W51.EvenWallCheck W51.ForcedHalf

private theorem at_head (x : List Nat) : x.headD 0=cell x 0 := by
  cases x <;> rfl

private theorem at_tail (x : List Nat) (i : Nat) : cell x.tail i=cell x (i+1) := by
  cases x <;> rfl

private theorem mix_length (x y z : List Nat) : (mix x y z).length=x.length := by
  induction x generalizing y z with
  | nil => rfl
  | cons a x ih => simp only [mix,List.length_cons,ih]

private theorem sweep_length (u v : List Nat) : (sweep u v).length=v.length-1 := by
  rw [sweep,mix_length,List.length_tail]

private theorem at_mix (x y z : List Nat) (i : Nat) (hi : i<x.length) :
    cell (mix x y z) i=cell x i ^^^ (cell y i ||| cell z i) := by
  induction x generalizing i y z with
  | nil => simp at hi
  | cons a x ih =>
    cases i with
    | zero => simp only [mix,cell,at_head]
    | succ i =>
      change cell (mix x y.tail z.tail) i=_
      rw [ih (i := i) (y := y.tail) (z := z.tail) (by change i+1<x.length+1 at hi; omega),
        at_tail,at_tail] <;> rfl

private theorem sweep_bit (u v : List Nat) (i lane : Nat) (hi : i+1<v.length) :
    (cell (sweep u v) i).testBit lane=xor ((cell v (i+1)).testBit lane)
      (((cell v i).testBit lane) || ((cell u i).testBit lane)) := by
  rw [sweep,at_mix _ _ _ _ (by rw [List.length_tail]; omega),at_tail,
    Nat.testBit_xor,Nat.testBit_or] <;> rfl

def inner (X : Nat → Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => false
  | j+1 => X t j

private theorem tick {X} (e : Evolves (fun _ => false) X) (t j : Nat) :
    X (t+1) j=xor (X t (j+1)) (X t j || inner X t j) := by
  cases j with
  | zero => exact e.1 t
  | succ j => exact e.2 t j

private theorem backward {X} (e : Evolves (fun _ => false) X) (t j : Nat) :
    xor (X (t+1) j) (X t j || inner X t j)=X t (j+1) := by
  rw [tick e]
  generalize X t (j+1)=a
  generalize (X t j || inner X t j)=b
  cases a <;> cases b <;> rfl

theorem reconstructed_length (m : Nat) (u v : List Nat) :
    (reconstruct m u v).length=m := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih => simp only [reconstruct,List.length_cons,ih]

/-- With m vertical readings, reconstruction yields the next m physical
sites in the initial row of any given zero-wall trajectory. -/
theorem reconstructed {X} (e : Evolves (fun _ => false) X) (m depth lane : Nat)
    (u v : List Nat) (size : m≤v.length)
    (low : ∀ t, t<m → (cell u t).testBit lane=inner X t depth)
    (atCol : ∀ t, t<m → (cell v t).testBit lane=X t depth) :
    ∀ i, i<m → (cell (reconstruct m u v) i).testBit lane=X 0 (depth+i) := by
  induction m generalizing depth u v with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    cases i with
    | zero =>
      change (v.headD 0).testBit lane=X 0 (depth+0)
      rw [at_head,Nat.add_zero,atCol 0 (by omega)]
    | succ i =>
      have more (t : Nat) (ht : t<m) :
          (cell (sweep u v) t).testBit lane=X t (depth+1) := by
        rw [sweep_bit _ _ _ _ (by omega),atCol (t+1) (by omega),
          atCol t (by omega),low t (by omega),backward e]
      change (cell (reconstruct m v (sweep u v)) i).testBit lane=_
      rw [ih (depth+1) v (sweep u v) (by rw [sweep_length]; omega)
        (fun t ht => atCol t (by omega)) more i (by omega)]
      rw [show depth+1+i=depth+(i+1) by omega]

/-- Every survivor represented in a lane has that bit set in the final
mask after k observations. This includes the evaluator's early exit. -/
theorem survives {X} (e : Evolves (fun _ => false) X) (k t lane live : Nat)
    (v : List Nat) (size : k≤v.length) (active : live.testBit lane=true)
    (atRow : ∀ j, j<k → (cell v j).testBit lane=X t j)
    (black : ∀ i, i<k → (t+i)%2=0 → X (t+i) 0=true) :
    (lastMask k t v live).testBit lane=true := by
  induction k generalizing t live v with
  | zero => exact active
  | succ k ih =>
    let next := if t%2=0 then live &&& v.headD 0 else live
    have good : next.testBit lane=true := by
      by_cases even : t%2=0
      · change (if t%2=0 then live &&& v.headD 0 else live).testBit lane=true
        rw [if_pos even,Nat.testBit_and,active,at_head,atRow 0 (by omega)]
        simpa only [Nat.add_zero,Bool.true_and] using black 0 (by omega) (by simpa only [Nat.add_zero] using even)
      · change (if t%2=0 then live &&& v.headD 0 else live).testBit lane=true
        rw [if_neg even,active]
    have nonzero : next≠0 := by
      intro h
      rw [h,Nat.zero_testBit] at good
      contradiction
    change (if next=0 then 0 else lastMask k (t+1) (sweep (0::v) v) next).testBit lane=true
    rw [if_neg nonzero]
    apply ih (t+1) next (sweep (0::v) v) (by rw [sweep_length]; omega) good
    · intro j hj
      rw [sweep_bit _ _ _ _ (by omega),atRow (j+1) (by omega),atRow j (by omega),tick e]
      have hm : (cell (0::v) j).testBit lane=inner X t j := by
        cases j with
        | zero => simp only [cell,inner,Nat.zero_testBit]
        | succ j => exact atRow j (by omega)
      rw [hm]
    · intro i hi even
      rw [show t+1+i=t+(i+1) by omega] at even ⊢
      exact black (i+1) (by omega) even

#print axioms reconstructed
#print axioms survives
end W51.EvenWallSound
