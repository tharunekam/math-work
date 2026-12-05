prelude
import SeedPairSeparation

/-! A settled single-seed moving strip cannot contain a long spatial patch
from any laboratory-time-periodic Rule 30 history. -/
namespace Rule30PairSeparation

def RuleLaw (x : Nat → Int → Bool) := ∀t i,
  x (t+1) i=(x t (i-1) ^^ (x t i || x t (i+1)))

/-- Agreement for a whole period transports to the full forward tail. -/
theorem agree_period {α : Type} (f g : Nat → α) (p : Nat) (hp : 0<p)
    (hf : ∀n, f (n+p)=f n) (hg : ∀n, g (n+p)=g n)
    (h : ∀n, n<p → f n=g n) (n : Nat) : f n=g n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases small : n<p
    · exact h n small
    · have a := hf (n-p)
      have b := hg (n-p)
      rw [show n-p+p=n by omega] at a b
      exact a.trans ((ih (n-p) (by omega)).trans b.symm)

/-- The interior of a matched laboratory-coordinate row interval remains
identical until its past light cone reaches either end. -/
theorem light_cone (x y : Nat → Int → Bool) (ux : RuleLaw x) (uy : RuleLaw y)
    (a : Nat) (lo hi : Int) (agree : ∀z, lo≤z → z≤hi → x a z=y 0 z)
    (k : Nat) (z : Int) (left : lo+(k:Int)≤z) (right : z≤hi-(k:Int)) :
    x (a+k) z=y k z := by
  induction k generalizing z with
  | zero => exact agree z (by omega) (by omega)
  | succ k ih =>
    rw [show a+(k+1)=a+k+1 by omega,ux (a+k) z,uy k z,
      ih (z-1) (by omega) (by omega),ih z (by omega) (by omega),
      ih (z+1) (by omega) (by omega)]

/-- A common temporal period p in the moving prefix excludes every spatial
2(p+q)-cell word from a laboratory-time q-periodic history at that row. -/
theorem no_periodic_patch (x y : Nat → Int → Bool)
    (seed : ∀ z, x 0 z=decide (z=0)) (ux : RuleLaw x) (uy : RuleLaw y)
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
  obtain ⟨k,_,diff⟩ := single_seed_separated x seed ux j i ij a (a+q)
  exact diff (agree_period (fun n => orbitPair x i (a+n)) (fun n => orbitPair x j (a+q+n))
    p hp fi fj all k)

end Rule30PairSeparation
#print axioms Rule30PairSeparation.agree_period
#print axioms Rule30PairSeparation.light_cone
#print axioms Rule30PairSeparation.no_periodic_patch
