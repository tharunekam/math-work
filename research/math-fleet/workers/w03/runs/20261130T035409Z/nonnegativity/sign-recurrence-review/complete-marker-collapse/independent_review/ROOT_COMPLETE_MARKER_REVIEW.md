# Independent root review of complete-marker collapse

**PASS.** Reviewed report SHA256 `444c3e5ac6051774d1455004be55e59106dcacfa2591e9698e192b08dfc3313b`, manifest `ace8accf7928472a63df8f5c65fbe0d86304cc4bf223483d1e5e1dd105eb62e7`.

The root reviewer independently reconstructed the formal derivative and the full-prime cutoff argument. For h>=1, the derivative is -mu(d)x^h sinh(log C_d) for odd h and mu(d)^2 x^h cosh(log C_d) for even h. Thus all nonsquarefree divisor terms disappear. Only at that point do the remaining weights sum to the exact normalizer.

At degree k=n-h, each extra prime q>k, including two, interchanges C_d with its inverse through degree k. The Möbius twist corrects the sign of sinh, while cosh is unchanged, so both normalized averages stabilize. The odd-h expression is the single-marker family at degree k+1; the even-h expression is the double-marker family at degree k+2. This establishes the claimed collapse with no missing prime-two factor.

The n=h boundaries are exactly zero for odd h and one for even h; n<h gives zero. The h=0 case is correctly excluded. The argument needs the complete sum over even cycle counts and does not justify an analogous fixed-length collapse. No numerical inference, positivity conclusion, or kernel verification is involved. The two base marker signs and the original full sign problem remain unproved by this identity.
