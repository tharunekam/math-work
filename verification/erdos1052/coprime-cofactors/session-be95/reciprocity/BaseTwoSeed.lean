module
prelude
public import QRBinarySign
public import QRPowerDivides

@[expose] public section
namespace BinaryCofactor53

theorem quadratic_character_binary_seed {q d : Nat} (prime : Nat.Prime q) (shape : q=4*d+1)
    (odd : ∃ v : Nat, d=2*v+1) : q∣2^(2*d)+1 := by
  have h := CofactorQR.power_divides (a:=2) prime (BinaryQR.sign prime shape odd)
  rwa [show q/2=2*d by omega] at h
end BinaryCofactor53
