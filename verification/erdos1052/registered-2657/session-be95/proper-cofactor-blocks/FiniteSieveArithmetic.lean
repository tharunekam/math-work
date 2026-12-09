module
prelude
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Lemmas
public import Init.Tactics

@[expose] public section
namespace Residual2657

theorem reduce_mod {k L d : Nat} (one : k%L=1%L) (div : d∣L) : k%d=1%d := by
  rw [←Nat.mod_mod_of_dvd k div,one,Nat.mod_mod_of_dvd 1 div]

theorem scaled_eq {k d : Nat} (one : k%d=1%d) : (2657*k)%d=2657%d := by
  calc (2657*k)%d = (2657*1)%d :=
          (Nat.mul_mod 2657 k d).trans
            ((congrArg (fun v : Nat => (2657%d*v)%d) one).trans (Nat.mul_mod 2657 1 d).symm)
       _ = 2657%d := by rw [Nat.mul_one]
end Residual2657
