# Erdős 1052, exceptional prime 65537

`Windows.lean` proves monotonicity of the exact balance after cross-multiplication in the natural numbers. For the upper bound, `some b` caps a power at `b` and `none` uses its limiting factor 1. Equal finite upper and lower inputs preserve the endpoint exactly. The same module shows that the 2-adic exponent is 16 modulo 32 and proves a prime-divisibility budget for each ordinary numerator prefix.

`Concrete.lean` uses the four possible 2-adic classes of an exponent outside 16ℕ. At odd exponents 9 divides the exceptional factor. At twice odd, 5 and 8681 give distinct parents of 3. At four times odd, 17 forces 9 in its successor. At eight times odd, 257 and 311537 give distinct parents of 3. This proves that the exceptional exponent is a positive multiple of 16. At 2-adic exponent 48 the forced 193, 97 chain produces 7² in an ordinary successor. Hence the two cases are 16 and at least 80.

`Fits.lean` defines `W115Phantom.smallWindow` and `W115Phantom.largeWindow` with unreduced lower endpoint `2*A*65537^16 / ((A+1)*(65537^16+1))`, where `A = 2^16` or `A = 2^80`. The respective upper endpoints are 131072/65537 and 2. The first window excludes prefixes whose numerator is divisible by 2^17.

Use the following in the case split for a normalized simple part `C`.

```lean
rcases OMA.W115.Windows.two_cases C with small | large
· have fit := OMA.W115.Windows.smallFits C small
  -- fit : OMA.W115.SimplePart.Fits C W115Phantom.smallWindow
· have fit := OMA.W115.Windows.largeFits C large
  -- fit : OMA.W115.SimplePart.Fits C W115Phantom.largeWindow
```

The local replay prepended imports of the checked `StateModel`, `Mathlib.Algebra.Ring.GeomSum` and `Mathlib.Tactic.NormNum.Prime` to the declaration bodies from `Windows.lean`, `Concrete.lean` and `Fits.lean`, in that order. `StateModel` imports the research copy of the canonical definitions through `SimpleCore`. The build completed with process exit 0 on Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The final five axiom reports are in `fits-build.log`. The public submission still requires the official root checker.
