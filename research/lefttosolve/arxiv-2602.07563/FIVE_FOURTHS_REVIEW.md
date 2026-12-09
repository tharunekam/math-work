# Independent review of the five-fourths full-disk bound

The manuscript `FIVE_FOURTHS_FULL_DISK.md` at Git blob
`e2f10d55271169358b1cef7d58ccd80f21e9ee6e` has been reviewed independently
by two solvers, including the integrator. The conclusion passes the
mathematical review below. Its absolute constant is an existence constant,
not an asserted numerical threshold.

## Exact scope

For integer \(m\ge n>k\ge2\), let
\(\beta=(n-k)/n\), \(\Lambda=\log(2k)\), and \(u=kz/(mn)\).
The actual, unconditioned minimum-matching transform is nonzero for
every \(|u|<1\) if
\[
m\ge Ck\Lambda\big[(k/\beta)^{1/4}+\Lambda/\beta^2\big].
\]
For \(\beta\ge\epsilon>0\), this gives \(O_\epsilon(k^{5/4}\log k)\).
If also \(n/k\le L\), it gives \(O_{\epsilon,L}(k^{5/4})\).
No conclusion for all comparable boards or for all near-saturated boards
follows from this sufficient condition.

The proof retains the physical endpoint identity and finite logarithmic
recursion in [the independently reviewed four-thirds theorem](FOUR_THIRDS_REVIEW.md).
No endpoint conditioning, replacement stage prices, or altered matching
distribution is used.

## Review of the improvement

1. The cases \(j\le k/2\) and \(d>j/2\) reduce to the earlier bounds.
   In the remaining range, \(d\le j/2\), \(j\ge k/2\), and
   \(\beta d\ge512\), the derivative bound for
   \(a(s)=ns/[k(n-k+s)]\) gives
   \(|x_{j-h}|\le4(H+h)/k\), while
   \(\Re x_{j-h}\ge\beta h/k\), with \(H=k|x_j|+d\).
   The exact transfer \(A=x/(x+c)\), \(c>0\), consequently has the stated
   lower bound on its squared inverse modulus. The zero transfer at
   \(\ell=d\) is handled separately and obeys the upper estimates.

2. With \(P=\beta d/256\ge2\), the elementary logarithm inequality gives
   Gaussian decay for \(h\le H\) and power decay for \(h\ge H\).
   The integer cutoff \(\lfloor H\rfloor\) is respected. Gaussian integral
   comparison and the convergent power tail bound the entire local product
   sum by \(O(H/\sqrt P)\); this is an analytic bound on every term,
   not an extrapolation from a sampled grid.

3. Expanding the nonnegative kernel recursion separates
   \(S_{j-1,d}\) into the first \(L_0=\lfloor j/2\rfloor\) terms and
   a remote remainder. The latter is at most
   \(9k\Pi_{L_0}/d\). Both \(L_0\le H\) and \(L_0>H\) give
   \(k\Pi_{L_0}\le6H\). Indices below \(d\) have zero kernel.
   The terminal multiplier bound
   \(d|\gamma_jT_{j,d}|\le\min(4,9d/(k|x_j|))\le13d/H\)
   then gives \(d|\gamma_j|S_{j,d}=O(\sqrt{d/\beta})\).

4. Taking the smaller of this estimate and the previous
   \(O(\sqrt{k/d})\) estimate gives \(O((k/\beta)^{1/4})\).
   Degrees with \(\beta d<512\) instead use the valid
   \(O(d\Lambda/\beta)\) comparison, hence \(O(\Lambda/\beta^2)\).
   The additional \(d/j\) part costs at most nine. This controls every
   degree in the same finite majorant, including the highest degree.

5. The previous coefficient majorant and deletion identity now use
   \(A=O(\Lambda)\) and
   \(B=O((k/\beta)^{1/4}+\Lambda/\beta^2)\).
   They prove nonvanishing of the exact terminal partition function once
   \(m\ge64kAB\). The no-death reference is nonzero inside the open unit
   disk. Constants may be enlarged to include the finitely many small-rank
   cases and \(\theta=k/m\le1/30\).

6. For the logarithm-free assertion, \(n/k\le L\) and
   \(\theta\le1/(2L)\) ensure
   \(\Re H_j\ge1-\beta/(1-\theta)\ge1/(2L)\).
   Bounded total variation of the degree-one coefficients gives
   \(A=O_L(1)\) by the same centered increment recursion.
   With \(\beta\ge\epsilon\), the remaining logarithm is absorbed by
   \(\log(2k)=O(k^{1/4})\), leaving the stated \(k^{5/4}\) scale.

## Exact replay and its limits

The integrator ran the complete, unmodified checker with Node.js v24.22.3.
It passed 3,534 exact one-stage squared-modulus inequalities and 510 exact
terminal multiplier inequalities. The former include 2,913 Gaussian-range
and 621 power-range instances. The ranks are 4,096, 8,192, and 16,384;
the chosen arguments include complex points near \(u=1\).
All rational arithmetic uses BigInt. Inputs formed as JavaScript integer
products remain below the exact-integer limit in these cases.

The pinned hashes, actual command, clean stdout and exit status are in
[FIVE_FOURTHS_REPLAY.json](FIVE_FOURTHS_REPLAY.json).
These computations corroborate the local identities. The universal
conclusion depends on the analytic proof reviewed above.

This is ordinary mathematical research. It has no Lean verdict, no
official catalog acceptance, and does not complete the unrestricted
radius-one conjecture.
