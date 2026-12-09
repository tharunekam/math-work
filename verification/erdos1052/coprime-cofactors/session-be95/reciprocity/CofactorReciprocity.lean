module
prelude
public import QRSeedExponent
public import QRSignDirect
public import QRPowerDivides

@[expose] public section
namespace Level18Uniform

theorem reciprocity_seed {k d q : Nat} (hq : q.Prime)
    (hshape : q = 2^(k+1)*d+1) (hres : q%53=2) : q ∣ 53^(2^k*d)+1 :=
  let h := CofactorQR.half_exponent hshape
  h.1 ▸ CofactorQR.power_divides (a:=53) hq (CofactorQRSign.sign hq h.2 hres)

end Level18Uniform
