import BaseTen
import Degree30ChartData
namespace MathFleet.W104.Degree30Ten
open OMA.S_oeis_a401119 MathFleet.W104.Degree30Chart
theorem passes_ambient {d : ℕ} (hd : d≠0) (hu : Nat.gcd d 1073741823=1) (hf : diffUnif 30 d=4) :
    passes10 d=true := by
  have hdiv := Nat.gcd_dvd_gcd_of_dvd_right d (by decide : 1023 ∣ 1073741823)
  rw [hu] at hdiv
  have hunit : Nat.gcd (d%1023) 1023=1 := by
    calc
      Nat.gcd (d%1023) 1023 = Nat.gcd 1023 d := (Nat.gcd_rec 1023 d).symm
      _ = Nat.gcd d 1023 := Nat.gcd_comm _ _
      _ = 1 := Nat.eq_one_of_dvd_one hdiv
  have h := BaseTen.qualifying_restriction (n:=30) (by decide) (by decide) hd hunit (Nat.le_of_eq hf)
  unfold passes10
  apply List.any_eq_true.mpr
  refine ⟨BaseTen.shift (d%1023),List.mem_range.mpr (Nat.mod_lt _ (by decide : 0<16)),?_⟩
  apply decide_eq_true
  rw [show seeds10=BaseTen.survivors by decide +kernel]
  exact h
#print axioms passes_ambient
end MathFleet.W104.Degree30Ten
