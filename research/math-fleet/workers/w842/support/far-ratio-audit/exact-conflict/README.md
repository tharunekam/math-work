# Exact conflicting-pair budget for the 453m construction

Scoped follow-up to W842's four-role construction, the 453m bound in
[the pinned source](https://github.com/tharunekam/math-work/tree/296433d43300117b793ba926d5a40db0c24096b1/research/math-fleet/workers/w842/support/affine-kernel-20261208/far-ratio),
and the occupancy sum candidate af831fc474270dd9790cda8d7a03ae292d1dbc37.
Original constructions credit Stacey, Weidl, Ranđelović, @ordinarybob and the
W842 contributors. This work changes only the collision estimate.

Let M=6q+E, A=30q+12E=5M+7E and D=M(M-1).
For two distinct sample positions in a role, the agreement probability is
p=A/D. Independence of all four role permutations implies the event
"some role agrees on the left and some role agrees on the right" has probability
(1-(1-p)^2)^2. This event contains every conflicting pair in the inherited
construction. Multiplying by the number D/2 of position pairs gives the
improved upper bound

    C(M) = A^2(2D-A)^2/(2D^3).

It is the exact expected count of the indicated superset of conflicts, not
necessarily the count of actual conflicts. The previous union bound was
U=2A^2/D. The exact saving is U*p*(1-p/4).

## Uniform extension

For fixed E≥2 and real M≥max(48,7E), put
F=294E^2 M-147E^2-28E M^3+322E M^2-84E M+40M^3+35M^2.
Differentiation gives C'(M)=A(2D-A)F/(2D^4).
The inequalities 28E-40≥8E, 322E+35≤340E,
and 294E^2 M≤42E M^2 show F≤E M^2(382-8M)<0.
Also A≤6M<2D and D>0. Thus C decreases on the entire range.
Every q≥q0 in the 453m construction meets these conditions with E=74.

There is a purely discrete certificate for E=74. Substitute q=74+x,
N=(30x+3108)^2(72x^2+12390x+532504)^2,
H=2((6x+518)(6x+517))^3. The difference N(x)H(x+1)-N(x+1)H(x)
has degree ten and eleven strictly positive integer coefficients, verified
by exact expansion. The Lean candidate proves this identity with ring,
and hence cross-multiplied monotonicity. It is NOT yet natively checked.

## 453m reproduction and improved certified slack

Hosted run 47995912472, job 147239082988, completed successfully at
2026-12-08T21:28:05Z on exact source 296433d43300117b793ba926d5a40db0c24096b1.
Both independent Node programs completed and diffed against their expected
outputs. The 4432 residue coefficients and 277 rows have matching digests.
The reported minimum old slack, rounded down to millionths, is 86276 at S=362.
See native-453-receipt.json for the extracted log evidence.

The separate exact Python/SymPy verifier checks the general derivative
identity, all eleven discrete polynomial coefficients, and all 277 first
orders q0 from the 453m profile. The minimum saving rounded down to millionths
is 22230 at S=362, q0=1913. Therefore the certified slack is at least
(86276+22230)/10^6 = 0.108506, uniformly for the 277 orders. For q≥q0,
combine the new decreasing collision bound with the original restricted
occupancy comparison before extending the dense sum by the weight estimate.
The integer deletion budget and 453m threshold remain unchanged.
49500 independent adjacent rational regression checks also passed.
This is an exact arithmetic improvement, not a new all-total range or a
native Lean proof of the full construction. Owner review and kernel checking
of the candidate remain outstanding.
