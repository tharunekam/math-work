prelude
import PeakDips
import UnboundedPrimes

namespace Erdos39.PeakDipRate
open PeakExtension PeakSequence PeakPrefix PeakDips

private theorem cube_small {X k : Nat} (hX : 262144<X) (h : (k-1)^4≤2*(X+1)) : k^3<X := by
  by_cases small : k≤64
  · have hs := Nat.pow_le_pow_left small 3
    change k^3≤262144 at hs
    omega
  · have exp := Nat.pow_le_pow_left (show k≤2*(k-1) by omega) 4
    rw [Nat.mul_pow] at exp
    change k^4≤16*(k-1)^4 at exp
    have mul := Nat.mul_le_mul_right (k^3) (show 64≤k by omega)
    have eq : k*k^3=k^4 := by rw [Nat.pow_succ k 3,Nat.mul_comm]
    rw [eq] at mul
    omega

/-- At an explicitly unbounded sequence of cutoffs, the full count of the
canonical peak extension even has its cube strictly below the cutoff. -/
theorem below_cube_root (many : ManyPrimes) (s : Stage) (N : Nat) :
    ∃ X>N, ((prefixList (union many s) (X+1)).length)^3<X := by
  obtain ⟨p,hp,_,dips,_⟩ := paired_cutoffs many s (max N 262145)
  have high := Nat.le_max_right N 262145
  have hN := Nat.le_max_left N 262145
  let X := 2*p^2-1
  have large : p<X := by
    have hs := Nat.mul_le_mul_left p (show 1≤p by omega)
    rw [Nat.mul_one] at hs
    change p<2*p^2-1
    rw [Nat.pow_succ,Nat.pow_one]
    omega
  refine ⟨X,by omega,?_⟩
  apply cube_small (by omega)
  exact dips.2

/-- Every starting Sidon stage has one infinite Sidon extension exhibiting
both the half-square-root peaks and these genuine cube-root dips. -/
theorem peaks_and_dips (s : Stage) :
    ∃ A : Nat → Prop, (∀ x, s.marks x → A x) ∧ Sidon A ∧ Peaks A ∧
      ∀ N : Nat, ∃ X>N, ((prefixList A (X+1)).length)^3<X := by
  have many : ManyPrimes := by
    intro n
    obtain ⟨p,h,_,prime⟩ := UnboundedPrimes.exists_prime_above n
    exact ⟨p,h,prime⟩
  refine ⟨union many s,fun x hx => ⟨0,hx⟩,?_,?_,below_cube_root many s⟩
  · intro _ ha _ hb _ hc _ hd he
    exact PeakExtension.sums (ruler many s) ha hb hc hd he
  · intro N
    obtain ⟨p,hp,prime,_,pk⟩ := paired_cutoffs many s N
    exact ⟨p,hp,prime,pk⟩

end Erdos39.PeakDipRate
