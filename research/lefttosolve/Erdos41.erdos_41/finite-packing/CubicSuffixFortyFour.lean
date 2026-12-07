module
prelude
public import CubicPeakSuffix
public import FifteenFourteenthsPrice

@[expose] public section
namespace Erdos41.CubicPeakSuffix
open FifteenFourteenthsPrice

/-- Every geometric price shell reaches a prefix ending with an entirely
bad suffix occupying at least one rank in every 44. -/
theorem shell (t : Nat) (ht : 0<t) (a : Nat → Nat) (mono : ∀i j,i≤j → a i≤a j)
    (inj : ∀i j,a i=a j → i=j) (uniq : ListTripleBridge.Unique (fun x => ∃i,a i=x)) :
    ∃i,14*t*64^8192<i ∧ i≤14*t*65^8192 ∧
      let n := i+i/43
      n≤44*(n-i+1) ∧ ∀j,i≤j → j≤n → j^3<a j := by
  have hp := Nat.mul_pos (by decide : 0<14) ht
  have bp : 0<2940*t^3 := Nat.mul_pos (by decide) (Nat.pow_pos ht)
  have scale : 14*(2940*t^3)=15*(14*t)^3 := by grind
  have loc : ListTripleBridge.Unique
      (fun x => ∃i,14*t*grid.K grid.J<i ∧ i≤14*t*grid.K 0 ∧ a i=x) := by
    intro xs ys hx hy nx ny eq
    apply uniq xs ys _ _ nx ny eq
    · intro x mem
      obtain ⟨i,_,_,e⟩ := hx x mem
      exact ⟨i,e⟩
    · intro y mem
      obtain ⟨i,_,_,e⟩ := hy y mem
      exact ⟨i,e⟩
  have hit := grid.violation 15 14 (14*t) (2940*t^3) hp bp (by decide) (by decide) scale
    separates a (fun i j _ _ _ _ => inj i j) loc
  rw [endpoints.1,endpoints.2] at hit
  obtain ⟨i,lo,hi,high⟩ := hit
  refine ⟨i,lo,hi,?_⟩
  simpa only [Nat.mul_one,Nat.one_mul] using
    suffix a mono i 1 43 15 14 (by decide) (by decide) high

set_option exponentiation.threshold 1000000
private theorem log_width : 2*(44:Nat)*65^8192≤2^185*43*64^8192 := by decide +kernel

/-- Each starting rank beyond the first valid dilation has a later
prefix within a factor 2^185 ending in a contiguous 1/44 bad suffix. -/
theorem every_scale (a : Nat → Nat) (mono : ∀i j,i≤j → a i≤a j)
    (inj : ∀i j,a i=a j → i=j) (uniq : ListTripleBridge.Unique (fun x => ∃i,a i=x))
    (N : Nat) (long : 14*64^8192≤N) :
    ∃i n,N<i ∧ n≤2^185*N ∧ i≤n ∧ n≤44*(n-i+1) ∧
      ∀j,i≤j → j≤n → j^3<a j := by
  let A := 14*64^8192
  let t := N/A+1
  have Apos : 0<A := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have rem := Nat.mod_lt N Apos
  have div := Nat.mod_add_div N A
  have small : A*(N/A)≤N := by omega
  have za : A*t≤2*N := by
    change A*(N/A+1)≤2*N
    rw [Nat.mul_succ]
    change A≤N at long
    omega
  obtain ⟨i,lo,up,larger,run⟩ := shell t (by unfold t;omega) a mono inj uniq
  have swap : A*t=14*t*64^8192 := by unfold A;ac_rfl
  have lo' : A*t<i := by rw [swap];exact lo
  have early : N<i := by
    change A*(N/A+1)<i at lo'
    rw [Nat.mul_succ] at lo'
    omega
  let n := i+i/43
  have span : 43*n≤44*i := by unfold n;omega
  have hi : 43*n ≤ t*(14*(44*65^8192)) := by
    calc 43*n ≤ 44*i := span
         _ ≤ 44*(14*t*65^8192) := Nat.mul_le_mul_left _ up
         _ = _ := by ac_rfl
  have span2 : t*(14*(44*65^8192))*2 ≤ (2^185*43)*(A*t) := by
    calc t*(14*(44*65^8192))*2 = (2*44*65^8192)*(14*t) := by ac_rfl
         _ ≤ (2^185*43*64^8192)*(14*t) := Nat.mul_le_mul_right _ log_width
         _ = _ := by unfold A; ac_rfl
  have endcap : (2*43)*n≤(2*43)*(2^185*N) := by
    calc (2*43)*n = (43*n)*2 := by ac_rfl
         _ ≤ t*(14*(44*65^8192))*2 := Nat.mul_le_mul_right _ hi
         _ ≤ (2^185*43)*(A*t) := span2
         _ ≤ (2^185*43)*(2*N) := Nat.mul_le_mul_left _ za
         _ = _ := by ac_rfl
  exact ⟨i,n,early,Nat.le_of_mul_le_mul_left endcap (by decide),
    (by unfold n;omega),larger,run⟩

end Erdos41.CubicPeakSuffix
#print axioms Erdos41.CubicPeakSuffix.shell
#print axioms Erdos41.CubicPeakSuffix.every_scale
