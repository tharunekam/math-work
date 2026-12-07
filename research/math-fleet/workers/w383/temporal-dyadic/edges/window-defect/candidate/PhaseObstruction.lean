prelude
import MatchedBoundary

namespace Rule30BoundaryObstruction

open Rule30SilentStrips (word)
open Rule30NextBoundary (left right enlarged)
def response (s : Nat) (inside : Nat → Bool) (t : Nat) :=
  (left t ^^ right (s+t)) ^^ inside t

private theorem phases : ∀ i : Fin 16,
    word 0xd2d2 (i.val+4)= !word 0xd2d2 i.val ∧
    word 0xeeee (i.val+4)=word 0xeeee i.val := by decide +kernel

private theorem left_anti (t : Nat) : left (t+4)= !left t := by
  rw [(enlarged (t+4)).1,(enlarged t).1]
  simpa only [word,Nat.mod_add_mod,Nat.mod_mod] using
    (phases ⟨t%16,Nat.mod_lt _ (by decide)⟩).1

private theorem right_per (t : Nat) : right (t+4)=right t := by
  rw [(enlarged (t+4)).2,(enlarged t).2]
  simpa only [word,Nat.mod_add_mod,Nat.mod_mod] using
    (phases ⟨t%16,Nat.mod_lt _ (by decide)⟩).2

private theorem bits (a b u v : Bool) :
    (((a ^^ b) ^^ u) ^^ (((!a) ^^ b) ^^ v))= !(u ^^ v) := by
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

/-- This is an identity for every relative flank phase and every interior sequence. -/
theorem lag_four (s : Nat) (inside : Nat → Bool) (t : Nat) :
    (response s inside t ^^ response s inside (t+4))= !(inside t ^^ inside (t+4)) := by
  unfold response
  rw [left_anti,show s+(t+4)=(s+t)+4 by omega,right_per,bits]

def count (f : Nat → Bool) (t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => count f t k + (f (t+k)).toNat

private theorem costs (a b u v : Bool) (h : (a ^^ b)= !(u ^^ v)) :
    (decide (u=v)).toNat≤a.toNat+b.toNat := by
  cases a <;> cases b <;> cases u <;> cases v <;> decide at h ⊢

/-- On any interval, equal interior bits at lag four require actual positive residuals
on that interval or its translate. No independence or limiting distribution is assumed. -/
theorem residual_count (s : Nat) (inside : Nat → Bool) (t n : Nat) :
    count (fun i=>decide (inside i=inside (i+4))) t n ≤
      count (response s inside) t n + count (response s inside) (t+4) n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have b:=costs _ _ _ _ (lag_four s inside (t+n))
    rw [show t+n+4=t+4+n by omega] at b
    simp only [count]
    omega

private theorem count_join (f : Nat → Bool) (t n m : Nat) :
    count f t (n+m)=count f t n+count f (t+n) m := by
  induction m with
  | zero => simp [count]
  | succ m ih =>
    rw [Nat.add_succ,count,count,ih]
    simp only [Nat.add_assoc]

/-- Exact half-frequency on every eight consecutive phases for any four-periodic interior. -/
theorem balanced (s : Nat) (inside : Nat → Bool) (period : ∀ i,inside (i+4)=inside i)
    (t : Nat) : count (response s inside) t 8=4 := by
  have complement (i : Nat) :
      (response s inside i).toNat+(response s inside (i+4)).toNat=1 := by
    have h:=lag_four s inside i
    rw [period,Bool.xor_self] at h
    cases a:response s inside i <;> cases b:response s inside (i+4) <;> simp_all
  have split (n : Nat) : count (response s inside) t n+count (response s inside) (t+4) n=n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h:=complement (t+n)
      rw [show t+n+4=t+4+n by omega] at h
      simp only [count]
      omega
  exact (count_join _ t 4 4).trans (split 4)

end Rule30BoundaryObstruction
#print axioms Rule30BoundaryObstruction.lag_four
#print axioms Rule30BoundaryObstruction.residual_count
#print axioms Rule30BoundaryObstruction.balanced
