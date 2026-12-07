prelude
import PeriodicPatch

namespace Rule30Leading
open Rule30PairSeparation

/-- Initial data to the east of the first black site are unrestricted. -/
def Leading (x : Nat → Int → Bool) := x 0 0=true ∧ ∀ z:Int,z<0 → x 0 z=false

theorem outside (x : Nat → Int → Bool) (seed : Leading x) (law : RuleLaw x)
    (t : Nat) (z : Int) (west : z < -(t:Int)) : x t z=false := by
  induction t generalizing z with
  | zero => exact seed.2 z (by omega)
  | succ t ih =>
    rw [law,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)]
    rfl

theorem leading_black (x : Nat → Int → Bool) (seed : Leading x) (law : RuleLaw x)
    (t : Nat) : x t (-(t:Int))=true := by
  induction t with
  | zero => simpa using seed.1
  | succ t ih =>
    rw [law,outside x seed law t _ (by omega),outside x seed law t _ (by omega),
      show -((t+1:Nat):Int)+1 = -(t:Int) by omega,ih]
    rfl

private theorem unxor (a b c : Bool) : xor (a ^^ (b || c)) (b || c)=a := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem pair_back (x : Nat → Int → Bool) (law : RuleLaw x) (i t : Nat) :
    orbitPair x i t=back (orbitPair x (i+1) t) (orbitPair x (i+1) (t+1)) := by
  let z := (i:Int)-1-(t:Int)
  unfold orbitPair back
  rw [show (i:Int)-2-(t:Int)=z-1 by dsimp [z];omega,
    show ((i+1:Nat):Int)-2-(t:Int)=z by dsimp [z];omega,
    show ((i+1:Nat):Int)-1-(t:Int)=z+1 by dsimp [z];omega,
    show ((i+1:Nat):Int)-1-((t+1:Nat):Int)=z by dsimp [z];omega,law t z,unxor]

theorem leading_separated (x : Nat → Int → Bool) (seed : Leading x) (law : RuleLaw x)
    (j i : Nat) (ij : i<j) (a b : Nat) :
    ∃k, k<j ∧ orbitPair x i (a+k)≠orbitPair x j (b+k) := by
  apply separated (orbitPair x) ?_ ?_ (pair_back x law) j i ij a b
  · intro t
    unfold orbitPair
    rw [outside x seed law t _ (by omega),outside x seed law t _ (by omega)]
  · intro t
    unfold orbitPair
    rw [outside x seed law t _ (by omega),show ((1:Nat):Int)-1-(t:Int)= -(t:Int) by omega,
      leading_black x seed law t]

/-- A common temporal period p in the moving prefix excludes every spatial
2(p+q)-cell word from a laboratory-time q-periodic history at that row. -/
theorem no_leading_patch (x y : Nat → Int → Bool)
    (seed : Leading x) (ux : RuleLaw x) (uy : RuleLaw y)
    (a lo hi p q : Nat) (hp : 0<p) (hq : 0<q) (wide : lo+2*(p+q)≤hi+1)
    (clock : ∀n, n≤hi+1 → ∀t, orbitPair x n (a+t+p)=orbitPair x n (a+t))
    (period : ∀k z, y (k+q) z=y k z) :
    ¬ ∀ z : Int, (lo:Int)-(a:Int)≤z → z≤(hi:Int)-(a:Int) → x a z=y 0 z := by
  intro equal
  let j := hi+1
  let i := j-q
  have qj : q≤j := by dsimp [j]; omega
  have ij : i<j := by dsimp [i]; omega
  have jl : j≤hi+1 := Nat.le_refl _
  have il : i≤hi+1 := by omega
  have all (k : Nat) (hk : k<p) :
      orbitPair x i (a+k)=orbitPair x j (a+q+k) := by
    have positions (c : Int) (hc : c=1 ∨ c=2) :
        x (a+k) ((i:Int)-c-((a+k:Nat):Int)) =
        x (a+q+k) ((j:Int)-c-((a+q+k:Nat):Int)) := by
      let z := (i:Int)-c-((a+k:Nat):Int)
      have zi : (j:Int)-c-((a+q+k:Nat):Int)=z := by dsimp [z,i,j] at *; omega
      have l := light_cone x y ux uy a ((lo:Int)-(a:Int)) ((hi:Int)-(a:Int)) equal k z
        (by dsimp [z,i,j] at *; omega) (by dsimp [z,i,j] at *; omega)
      have r := light_cone x y ux uy a ((lo:Int)-(a:Int)) ((hi:Int)-(a:Int)) equal (k+q) z
        (by dsimp [z,i,j] at *; omega) (by dsimp [z,i,j] at *; omega)
      rw [show a+(k+q)=a+q+k by omega] at r
      rw [zi]
      exact l.trans ((period k z).symm.trans r.symm)
    unfold orbitPair
    rw [positions 2 (Or.inr rfl),positions 1 (Or.inl rfl)]
  have fi (n : Nat) : orbitPair x i (a+(n+p))=orbitPair x i (a+n) := by
    rw [← Nat.add_assoc]
    exact clock i il n
  have fj (n : Nat) : orbitPair x j (a+q+(n+p))=orbitPair x j (a+q+n) := by
    have e := clock j jl (q+n)
    simpa only [Nat.add_assoc] using e
  obtain ⟨k,_,diff⟩ := leading_separated x seed ux j i ij a (a+q)
  exact diff (agree_period (fun n => orbitPair x i (a+n)) (fun n => orbitPair x j (a+q+n))
    p hp fi fj all k)

end Rule30Leading
#print axioms Rule30Leading.outside
#print axioms Rule30Leading.leading_black
#print axioms Rule30Leading.leading_separated
#print axioms Rule30Leading.no_leading_patch
