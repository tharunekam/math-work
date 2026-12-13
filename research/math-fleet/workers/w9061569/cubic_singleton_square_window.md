# Growing square windows for the cubic-plus-singleton obstruction

Continuation of 1750777db331d195dd55f8241b56446d9b53a052 (cubic_singleton_fixed_square_shift.md), not a new root proof.

**Theorem.** In the notation and actual-graph setting of that note, allow d=h²+ell with h a positive integer tending to infinity, ell integral and 16 ell² <= h. The conclusions for fixed shifts extend uniformly to this growing window: along odd h the assumed cubic-plus-singleton spectrum with r=o(h) exceptions is impossible; along even h it is impossible when the principal factor is quadratic and the only exception is its other conjugate. In particular this excludes the indicated irregular six-eigenvalue family throughout growing windows about every sufficiently large square, at both nearest Ramsey bands. The estimate is asymptotic, not an explicit numerical threshold; other spectral types and the unrestricted Ramsey root remain open.

## Uniform reduction

Since sqrt(d)-h=o(1), Sections 1–3 of the preceding note apply unchanged to any hypothetical sequence, after passage to subsequences. Indeed the bounded integer singleton offset relative to sigma*h is a limiting offset relative to sigma*sqrt(d); the centered second-moment equation has the same leading terms. Thus C=t+e is eventually -1 or 0, e=-h, and (C,V,alpha0) belongs to {(-1,-3,1/4),(0,-4,0),(0,-2,1/2)}, where V=W2+e²-4d, alpha=mean degree surplus and alpha0 its limit. In particular V is exactly integral and constant on the chosen subsequence. M,K denote cubic and singleton multiplicities and delta=K-M. We retain the exact trace and count:
 (4h+C)M=h(N-1-r)-lambda-exception_trace,
 delta=(MC+lambda+exception_trace)/h.
Since N=h^4+O(h^(5/2)), lambda=O(h²), exception_trace=O(rh)=o(h²), these yield uniformly
 M/N=1/4-C/(16h)+O(h^-2), delta/N=C/(4h)+O(h^-2).
The second trace identity, with singleton residual -ell, yields
 alpha=1+VM/N-ell*delta/N+o(1/h)
      =alpha0-CV/(16h)-C ell/(4h)+o(1/h).
Here lambda²/N=1+O(1/d), the exception second residual divided by N is o(1/h), and ell*O(h^-2)=o(1/h).

## Renormalized Newton residual

Put X=q+h³, q the integer third elementary coefficient of the cubic, and Y=X+2ell*h (integer). If R_d denotes the sum of (z²-d)² over the three cubic roots, substituting W=V+4ell in equation (8) of the preceding note and adding the singleton residual gives the exact identity
 R_d+ell² = 2V h²+4(h+C)Y+(-2C³+2CV)h-C⁴/2+C²V+V²/2
              +(4C²+2V)ell+4ell².                         (A)
This is a polynomial identity with no asymptotic truncation.

The graph energy identity E=M(R_d+ell²)+delta*ell²+exception_energy and E=(3/2-2alpha)d³+O(d²) imply
 R_d+ell²=(-2-2V)h²+(2C ell-C/2)h+o(h).                  (B)
For detail: exception_energy/M=O(r)=o(h), delta*ell²/M=O(1), and d³/N=d+O(1)=h²+ell+O(1). Multiplying the expansion of N/M=4+C/h+O(h^-2) by the expansion of 3/2-2alpha above gives the h-linear coefficient (3/2-2alpha0)C+CV/2+2C ell=-C/2+2C ell. Terms O(ell), O(1), and o(h) are absorbed into o(h); all estimates hold along the hypothetical sequence.

For C=-1,V=-3, (A) becomes
 R_d+ell²=-6h²+4(h-1)Y+8h+1-2ell+4ell².
Comparison with (B), then division by 4(h-1), gives
 Y=(5/2)h-ell/2+5/8-ell²/h+o(1).
Indeed the ell-linear numerator -2ell*h+2ell is exactly divisible by h-1. Consequently the integer 8Y-20h+4ell-5 equals -8ell²/h+o(1), which is in (-1,1) eventually because 0<=ell²/h<=1/16. But that integer is -1 modulo four. Contradiction.

For C=0, (A),(B) give
 Y=(-1/2-V)h-ell²/h+o(1).
Thus the integer 2Y+(1+2V)h lies in (-1,1) eventually, and is zero. For odd h its parity is odd, contradiction. For even h this forces the exact equality Y=(-1/2-V)h, leaving V=-4 or -2.

## Even-root case with quadratic principal factor

Assume r=1 with other principal conjugate beta. The trace of the quadratic is an integer T=lambda+beta=delta*h. Since lambda=d+O(1), beta=O(h), and ell=o(h), delta=h+b with bounded integer b. Then M=(N-2-h-b)/4. The exact centered second trace gives alpha=alpha0+O(1/d): its contributions beyond alpha0 are O(1/d) from lambda²/N, beta²/N and 2d/N, O(h/N) from M/N, and O(ell*h/N)=o(1/d) from -ell*delta/N. The energy divided by M is now (6-8alpha0)d+O(1), since M=N/4+O(h), and the one exception contributes O(1) after division. Also delta*ell²/M=o(1). Hence R_d+ell²=(6-8alpha0)d+O(1).

With the exact Y from the preceding paragraph, identity (A) reduces to
 R_d+ell²=(-2-2V)h²+V²/2+2V ell+4ell².
Subtract (6-8alpha0)d=(-2-2V)(h²+ell) to get
 4ell²+(2+4V)ell+V²/2=O(1).
For V=-4 or -2 the left side is at least 2ell²-25, by completing the square. Thus ell is bounded, despite the allowed growing window. Pass to a subsequence of fixed integer ell and apply Section 5 of the already committed fixed-shift proof. Its quarter-integrality contradiction excludes the remaining case.

## Scope

These are actual-graph obstructions using the earlier signed fifth-moment inequality and the exact low-order walk identities. The growing-window proof does not claim a general Ramsey bound. Its polynomial transformation, finite integer rounding and quadratic growth estimates have independent scalar Lean auxiliaries; the graph spectral extraction and asymptotic steps are mathematical, not fully kernel-formalized.
