prelude
import DiagonalParity
import TemporalMotifs

namespace Rule30Diagonal
open Rule30Motif

/-- The difference of two parity indicators for the characteristic gates seen by
successive even and odd center times. -/
def skew (s : Orbit) (k : Nat) : Int :=
  bit (gates s k (-(k:Int)-1) (k+1)) - bit (gates s k (-(k:Int)) k)

def discrepancy (s : Orbit) (n : Nat) : Int := total (fun t => sign (s t 0)) n

private theorem signs (a b : Bool) : sign (!a)+sign b=(bit b-bit a)+(bit b-bit a) := by
  cases a <;> cases b <;> decide

theorem pair_sign (s : Orbit) (ini : Seed s) (h : Step s) (k : Nat) :
    sign (s (2*k) 0)+sign (s (2*k+1) 0)=skew s k+skew s k := by
  rw [center_even s ini h,center_odd s ini h]
  exact signs _ _

theorem even_imbalance (s : Orbit) (ini : Seed s) (h : Step s) (n : Nat) :
    discrepancy s (2*n) = total (skew s) n+total (skew s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have two : 2*(n+1)=2*n+1+1 := by omega
    rw [two]
    change discrepancy s (2*n)+sign (s (2*n) 0)+sign (s (2*n+1) 0)=
      (total (skew s) n+skew s n)+(total (skew s) n+skew s n)
    have a:=pair_sign s ini h n
    omega

theorem sublinear_skew_iff (s : Orbit) (ini : Seed s) (h : Step s) :
    Sublinear (discrepancy s) ↔ Sublinear (total (skew s)) := by
  constructor
  · intro decay k hk
    obtain ⟨m,hm⟩:=decay k hk
    refine ⟨m,fun n hn => ?_⟩
    have e:=hm (n+n) (by omega)
    have d : n+n=2*n := by omega
    rw [d,even_imbalance s ini h n] at e
    simp only [Int.natCast_mul,Int.cast_ofNat_Int,Int.mul_add] at e
    omega
  · intro decay k hk
    obtain ⟨m,hm⟩:=decay (k+k) (by omega)
    refine ⟨2*m+2*k+2,fun N hN => ?_⟩
    let n:=N/2
    have mn : m≤n := by dsimp [n]; omega
    have kn : k≤n := by dsimp [n]; omega
    have bound:=hm n mn
    have split : N=2*n ∨ N=2*n+1 := by dsimp [n]; omega
    simp only [Int.natCast_add,Int.add_mul] at bound
    rcases split with ev|od
    · rw [ev,even_imbalance s ini h n,Int.mul_add]
      simp only [Int.natCast_mul,Int.cast_ofNat_Int]
      omega
    · rw [od]
      change -((2*n+1:Nat):Int)≤(k:Int)*(discrepancy s (2*n)+sign (s (2*n) 0)) ∧
        (k:Int)*(discrepancy s (2*n)+sign (s (2*n) 0))≤((2*n+1:Nat):Int)
      rw [even_imbalance s ini h n,Int.mul_add,Int.mul_add]
      cases s (2*n) 0 <;> simp [sign,bit] <;> omega

end Rule30Diagonal

#print axioms Rule30Diagonal.pair_sign
#print axioms Rule30Diagonal.even_imbalance
#print axioms Rule30Diagonal.sublinear_skew_iff
