# Exact eventual differential uniformity ten for cubic twists of Gold permutations

Let $n\ge 2$ be even and $1\le s<n$ with $\gcd(s,n)=2$. Write $D=2^s$, $c=D+1$, $S=2^n$ and $\chi(x)=x^{t(S-1)/3}$ for $t=1$ or two. Suppose $f(x)=\chi(x)x^c$ on nonzero inputs is a permutation, and set $f(0)=0$. Then its differential uniformity is at most ten in **every** such degree. For any fixed $s$ it is **exactly ten** in all sufficiently large admissible degrees. Both statements include the reciprocal permutation. All counts below refer to increment one, since scaling inputs transports the full spectrum to any other nonzero increment.

## Why ten is the upper bound

A permutation forces $n\equiv2\pmod4$: otherwise $s\equiv2\pmod4$, and five divides $c$, $(S-1)/3$ and the exponent of $f$. Thus $h=n/2$ is odd and $c$ is coprime to $S-1$. For the latter assertion, a common prime divisor would have $2^s\equiv-1$ and $2^n\equiv1$, whereas $n/\gcd(n,s)$ is odd. Extend $\chi$ to zero by putting $\chi(0)=1$ solely to assign the endpoints to a pair. Let $\omega$ be a primitive cube root in the field.

If $\chi(x)=\chi(x+1)=\lambda$, the output is $b=\lambda(x^D+x+1)$. Its relative trace from $F$ to $\mathbb F_4$ equals $\lambda$, because the trace kills $x^D+x$ and $h$ is odd. Thus $b$ determines the only possible common color and there are at most four such inputs, since the kernel of $x^D+x$ is $\mathbb F_4$.

If the colors differ, they are the pair $\{\nu\omega,\nu\omega^2\}$ for a unique $\nu\in\mathbb F_4^\times$. Orient the pair by taking $x=Z+\omega^2$ to have color $\nu\omega$. Then the mixed-pair identity gives $b=\nu(Z^c+1)$. The field map $Z\mapsto Z^c$ is bijective, so for each $b,\nu$ there is at most one unordered pair. Three values of $\nu$ contribute at most six inputs in total. The argument includes the endpoint pair at $b=1$. [Kernel-checked mixed-pair identity](GoldCharacter.lean)

## A curve realizing all ten inputs at one output

Take a variable $X$, let $B=X^D+X+1$, and adjoin three coordinates satisfying $Z_\nu^c=1+B/\nu$, one for each $\nu\in\mathbb F_4^\times$. Over the algebraic closure the three polynomials have disjoint zero sets of $D$ simple roots. Their private valuations imply geometric Kummer degree $c^3$, for the full integer $c$ even when composite. This system defines a geometrically connected smooth projective model $C$ over $F$. Its branch locus on the $X$-line consists of the $3D$ simple roots and infinity. Inertia has order $c$ at each (the pole order $D$ is coprime to $c$), and every ramification is tame. Hence
$$
2g_C-2=c^3[-2+(3D+1)(1-1/c)].
$$

Impose ten character conditions on $C$: all four $X+a$, $a\in\mathbb F_4$, have color one, and for each $\nu$ the colors at $Z_\nu+\omega^2,Z_\nu+\omega$ are respectively $\nu\omega,\nu\omega^2$. For each condition adjoin the cube root of the function divided by an $F$-constant of the prescribed character value. These constants exist since $\chi$ is onto. The resulting cover $E$ has full geometric degree $T=3^{10}$, as follows.

At $X=a\in\mathbb F_4$, $B=1$. Of the three $Z$-coordinates, $Z_1$ is zero. Each of the other two coordinates has $c$ choices above the geometric point, at most one of which could be a zero of an associated mixed factor. Choose both to avoid these zeros. The valuation of $X+a$ here is $c\equiv2\pmod3$, and none of the nine other functions vanishes or has a pole. This eliminates the four pure coefficients from any cubic relation. For a specified mixed zero $Z_\nu=e\in\{\omega,\omega^2\}$, one has $B=\nu(1+e^c)=\nu e\ne\nu$. The different coordinate $Z_B$ is zero and gives the sole ramification on the $X$-line there. The remaining coordinate can be chosen to avoid its mixed zeros. The selected mixed factor has valuation $c$, since the zero before that ramification was simple. Any simultaneous pure zero has already been handled. This eliminates each of the six mixed coefficients. The argument proves geometric connectedness for the actual constants chosen.

The precise number of geometric branch points of $E\to C$ is
$$
R=(3D-4)(2c-1)+5c^2.
$$
Indeed each of the four values $X=a$ contributes its full $c^2$ places. At each of the remaining $3D-4$ finite branch values of $C$ there are two nonzero $Z$ coordinates. Each has exactly one forbidden value among $c$ choices, leaving $2c-1$ places at which at least one mixed factor vanishes. Finally the $c^2$ places above infinity are poles of $X+a$ of order $c$. These are all the zeros or poles of the ten functions. At each the geometric inertia has order three by a nonzero valuation modulo three and tame cyclicity. Consequently
$$
2g_E=2+T\left[(2g_C-2)+2R/3\right].
$$
Hasse–Weil and removal of the branch locus guarantee a good rational point whenever
$$
S+1-(2g_E)\sqrt S-(T/3)R>0.
$$
At each good rational point the four pure inputs and all three mixed pairs yield the same $B$. The pure orbit is closed under adding one and cannot intersect a mixed pair. Distinct mixed pairs have different unordered color sets, so all ten inputs are distinct. Combined with the universal upper bound this proves equality. With $s$ fixed the displayed genus and deletion bound are independent of $n$ and of the character orientation. The saturation argument is a written proof using the Hasse–Weil theorem; the earlier Lean audit covers its basic field identities.

[Character-twist construction](GOLD-CHARACTER.md) · [Complete direct spectra in small fields](spectra.jsonl) · [Spectrum checker](spectrum.py)
