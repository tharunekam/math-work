import Stride24B0
import Stride24B1
import Stride24B2
import Stride24B3
import Stride24B4
import Stride24B5
namespace A154258.ProgressionOccupancy
private theorem every_quad (i : Fin 6) (u : Fin 4) (j k l : Fin 24) :
    checked (4*i.val+u.val) j.val k.val l.val := by
  fin_cases i
  · exact checked0 u j k l
  · exact checked1 u j k l
  · exact checked2 u j k l
  · exact checked3 u j k l
  · exact checked4 u j k l
  · exact checked5 u j k l

theorem four_stride_hits_force_divisor {d s : ℕ} (i j k l : Fin 24)
    (ij : i.val<j.val) (jk : j.val<k.val) (kl : k.val<l.val)
    (hj : (d:ℤ)∣(Nat.fib (s+3*j.val):ℤ)-(Nat.fib (s+3*i.val):ℤ))
    (hk : (d:ℤ)∣(Nat.fib (s+3*k.val):ℤ)-(Nat.fib (s+3*i.val):ℤ))
    (hl : (d:ℤ)∣(Nat.fib (s+3*l.val):ℤ)-(Nat.fib (s+3*i.val):ℤ)) : d∣clearing := by
  have tri (u v : Fin 24)
      (hu : (d:ℤ)∣(Nat.fib (s+3*u.val):ℤ)-(Nat.fib (s+3*i.val):ℤ))
      (hv : (d:ℤ)∣(Nat.fib (s+3*v.val):ℤ)-(Nat.fib (s+3*i.val):ℤ)) :
      d∣(triangle (strideRow i.val) (strideRow u.val) (strideRow v.val)).natAbs := by
    rw [stride_correct i,stride_correct u,stride_correct v]
    have h := divisor_of_three_equal (s:=s) (row (3*i.val)) (row (3*u.val)) (row (3*v.val))
      (by simpa only [coordinates] using hu) (by simpa only [coordinates] using hv)
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
  have ix := i.isLt
  have z := every_quad ⟨i.val/4,by omega⟩ ⟨i.val%4,by omega⟩ j k l
  change checked (4*(i.val/4)+i.val%4) j.val k.val l.val at z
  rw [show 4*(i.val/4)+i.val%4=i.val by omega] at z
  exact dvd_trans (Nat.dvd_gcd (tri j k hj hk) (Nat.dvd_gcd (tri j l hj hl) (tri k l hk hl)))
    (z ij jk kl)

#print axioms four_stride_hits_force_divisor
end A154258.ProgressionOccupancy
