module
prelude
public import PrefixFibonacci
import Init.ByCases
import Init.RCases
import Init.Data.Int.Pow
import Init.Data.Nat.Dvd
@[expose] public section
namespace SunA154258.PrimeSquareSieve
open SunA154258.HardRectangle SunA154258.QuartetCore SunA154258.ConsecutiveShifts.PrefixFibonacci

private theorem next_bounds (s : Nat) (hs : 2≤s) :
    fastFib s < fastFib (s+1) ∧ fastFib (s+1) ≤ 2*fastFib s := by
  have add := fstep (s-1)
  have pos := fib_mono 1 (s-1) (by omega)
  have le := fib_mono (s-1) s (by omega)
  have one : fastFib 1=1 := by decide
  rw [show s-1+2=s+1 by omega,show s-1+1=s by omega] at add
  omega

theorem shift_growth (s m : Nat) (hs : 2≤s) : fastFib (s+m) ≤ 2^m*fastFib s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := (next_bounds (s+m) (by omega)).2
    have b := Nat.mul_le_mul_left 2 ih
    change fastFib (s+m+1) ≤ 2^(m+1)*fastFib s
    rw [Nat.pow_succ,Nat.mul_comm (2^m) 2,Nat.mul_assoc]
    omega

def PeriodIncrement (M L : Nat) := ∀ s, ∃ u, fastFib (s+L)=fastFib s+M*u

theorem iter_period {M L : Nat} (period : PeriodIncrement M L) (s j : Nat) :
    ∃ u,fastFib (s+j*L)=fastFib s+M*u := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv⟩ := period (s+j*L)
    refine ⟨u+v,?_⟩
    calc
      fastFib (s+(j+1)*L) = fastFib ((s+j*L)+L) := by rw [Nat.succ_mul,Nat.add_assoc]
      _ = (fastFib s+M*u)+M*v := by rw [hv,hu]
      _ = _ := by rw [Nat.mul_add,Nat.add_assoc]

def advanced (s t j L : Nat) := fastFib (s+j*L)+(fastFib t)^2
def residual (p s t j L : Nat) := p^2+advanced s t 0 L-advanced s t j L

theorem larger_shift {s t i j L : Nat} (hs : 2≤s) (hL : 0<L) (lt : i<j) :
    advanced s t i L < advanced s t j L := by
  have il := Nat.mul_lt_mul_of_pos_right lt hL
  have fs := (next_bounds (s+i*L) (by omega)).1
  have le := fib_mono (s+i*L+1) (s+j*L) (by omega)
  unfold advanced
  omega

theorem residual_facts (M L k p s t j : Nat) (period : PeriodIncrement M L)
    (hs : 2≤s) (hsmall : fastFib s+(fastFib t)^2 ≤ 2*p) (idx : j≤k)
    (large : 2^(k*L+1)+2≤p) :
    2*p ≤ residual p s t j L ∧
    residual p s t j L + advanced s t j L = p^2+fastFib s+(fastFib t)^2 ∧
    ∃ u, residual p s t j L + M*u=p^2 := by
  let B := 2^(k*L)
  have powpos : 1≤B := Nat.two_pow_pos _
  have ij := Nat.mul_le_mul_right L idx
  have inc := fib_mono (s+j*L) (s+k*L) (by omega)
  have gr := shift_growth s (k*L) hs
  have sc := Nat.mul_le_mul_right ((fastFib t)^2) powpos
  have hi := Nat.mul_le_mul_left B hsmall
  have grow : advanced s t j L ≤ (2*B)*p := by
    change fastFib (s+j*L)+(fastFib t)^2 ≤ (2*B)*p
    rw [Nat.mul_add] at hi
    rw [← Nat.mul_assoc B 2 p,Nat.mul_comm B 2] at hi
    simp only [Nat.one_mul] at sc
    change fastFib (s+k*L) ≤ B*fastFib s at gr
    omega
  have lb : 2*B+2≤p := by
    change 2*(2^(k*L))+2≤p
    rw [Nat.pow_succ,Nat.mul_comm (2^(k*L)) 2] at large
    exact large
  have mul := Nat.mul_le_mul_right p lb
  rw [Nat.add_mul] at mul
  obtain ⟨u,hu⟩ := iter_period period s j
  have zer : advanced s t 0 L=fastFib s+(fastFib t)^2 := by simp [advanced]
  have eq : advanced s t j L = fastFib s+(fastFib t)^2+M*u := by
    unfold advanced
    omega
  unfold residual
  have psq : p^2=p*p := by simp [Nat.pow_succ]
  simp only [zer,psq]
  exact ⟨by omega,by omega,u,by omega⟩

theorem collapse_impossible {M d p r u : Nat} (hm : d ∣ M) (hr : d ∣ r)
    (eq : r+M*u=p^2) : d ∣ p^2 := by
  rw [← eq]
  exact Nat.dvd_add hr (Nat.dvd_trans hm (Nat.dvd_mul_right M u))

#print axioms iter_period
#print axioms larger_shift
#print axioms residual_facts
#print axioms collapse_impossible
end SunA154258.PrimeSquareSieve
