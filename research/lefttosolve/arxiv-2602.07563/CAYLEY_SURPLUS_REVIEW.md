# Independent review of the Cayley boundary faces and surplus band

The two mathematical manuscripts have been read independently of their author.
The boundary-face proof and the growing surplus band pass review. The integrator
also replayed the complete integer checker and wrote a separate exact finite-difference
check of the second-layer formula.

## What is established

For the physical matching transform's normalized cleared polynomial \(V(x,y,u)\),
where \(x=m-k\), \(y=n-k\), and \(d=k(k-1)/2\), the first manuscript proves
integrality, symmetry, the coordinate degree bounds, and three positive boundary
faces of its squared Cayley coefficient array.

The second manuscript proves that \(C_1/L\) has positive real part on the closed
unit disk, where \(C_h=[x^{d-h}]V\) and \(L=C_0\). It also proves that
\(C_h\) is zero-free there for \(0\le h\le10^{-5}k\), uniformly for real \(y\ge0\).
The corresponding paired angular coefficients are positive pointwise in \(y,t\).
The saturated second angular layer has positive coefficients in \(t^2\).
These conclusions do not cover every middle surplus coefficient and do not
prove nonvanishing of the full polynomial at every finite \(x,y\).

## Boundary-face audit

- The path product contains exactly one chosen factor for every positive
  holding state. A visited horizon or death cancels its pivot with the
  appropriate physical jump weight. Zero-population crossings carry no
  positive holding time. A path visits at least one positive state in every
  row, so there are at most \(d\) omitted pivots.
- Each term is divisible by \(k^k\); all \(k\) last-row factors retain an
  \(n\) factor after this division. The resulting polynomial is integral
  after localizing only at \(m\). The actual transposition identity gives
  the corresponding localization at \(n\). Their intersection is the
  integer polynomial ring, so no unproved divisibility is assumed.
- Removing \((mn)^k\) from the cleared path formula gives the stated
  coordinate degrees. The no-death path supplies the exact highest
  surplus coefficient. Its spectral factors have real zeros strictly
  outside the unit disk.
- The complementary-law atom gives the exact \(u=1\) product. The interior
  pivot has strictly positive coefficients on \(1,x,y,xy\); the remaining
  factors fill the complete bidegree support. For the two leading
  dimension faces, each paired Cayley factor is
  \((a+b)^2+(a-b)^2t^2\), with positive complete support in the other
  surplus variable.

## Surplus-band audit

The next coefficient is extracted from one-death terms, not from a modified
conditional cost. Its formula is
\[
C_1/L=\sum_{j<i}\left(k-\frac{j}{1-\beta_{ij}u}\right)+g_k.
\]
The exact one-death recurrence gives the stated positive-weight expression
for \(g_k\). The maximum disk ratios occur simultaneously at \(n=k,u=-1\),
giving \(\Re g_k\ge-d/3\). The other sum has real part at least
\(\binom{k}{3}\). Rank three is strict because equality would require
both \(u=-1\) and \(u=1\); rank two is checked by its exact polynomial.

For the growing band, complex row dimension \(m\) is an analytic continuation
parameter, not a probability parameter. With \(M=|m|\), comparison to the
positive-real pivot loses at most \(2k/(M-k)\). Since the degree ratio is at
least \(1/k\), the margin remains \(1-v+v/3\) for \(M\ge100k^2\).
The small-argument recurrence and the large-argument binomial translation
both bound every normalized endpoint moment by \((9k/M)^a\).
The full endpoint sum, including all death counts, consequently gives
\(|T|\le\exp(10k^2/M)<2\).

This proves a genuine analytic bound on the entire reciprocal-surplus disk
\(|z|\le1/(200k^2)\). Its origin is removable. Cauchy estimates give
\(\|T-1\|_r\le2q/(1-q)\), where \(q=200k^2r\).
The logarithmic product correction is bounded by
\(2k^4r^2/(1-2kr)\). Taking \(r=h/|S|\), using
\(\Re S\ge k^3/16\), makes both errors small for \(h\le10^{-5}k\).
The normalized coefficient is within \(1/4\) of one.

The angular lower bound uses the paired product directly, with positive
linear exponent \(2\Re S\). It does not follow by summing separate
complex lower bounds. The stated numerical constants give a paired
nonlinear error less than \(1/4\). Continuity extends the polynomial
coefficient conclusions to the closed unit circle. For ranks two and
three the specified growing band consists only of the leading term.

## Exact execution

The original checker passed 180 independent path comparisons involving
61,560 histories, 204 endpoint-product evaluations, and 90 highest finite
differences. The integrator's separate checker evaluated the literal
triangle 1,344 times to compare 112 second coefficients with the rational
one-death formula. For a polynomial of degree \(d\), that checker uses
\[
[x^{d-1}]V=\frac{\Delta^{d-1}V(0)}{(d-1)!}
            -\binom d2[x^d]V,
\]
which correctly removes the leading term's contribution.

Both full scripts ran with Node.js v24.22.3 and exit status zero.
All polynomial and fraction arithmetic is exact BigInt arithmetic.
The complete stdout and immutable source hashes are recorded in
[CAYLEY_SURPLUS_REPLAY.json](CAYLEY_SURPLUS_REPLAY.json).
The computations corroborate formulas; the universal results rest on
the proofs reviewed above. There is no new Lean verdict, official
acceptance, or claim that the unrestricted matching conjecture is solved.
