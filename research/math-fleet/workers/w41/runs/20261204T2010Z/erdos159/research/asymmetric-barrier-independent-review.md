# Independent review of the growing-support construction

Reviewed: `asymmetric-exchange-barrier.md`, SHA-256
`4dcd8df419a6aa4f1803762febf2ea5ab0221537dd20ccc09eebbf18a13e4bb9`.
The reviewer is independent of the construction's author.

The construction separates bounded exchanges from the genuinely global
maximum-independent-set condition. I checked the following points.

1. For fixed 3/2<p<2 the number of full slopes L is asymptotic to
   (C/2)*ceil(log q)^p*q^(p-1), so disjoint point/line/spare/private slopes
   avoiding D and -D do exist for sufficiently large primes. Partial rows
   calibrate the integer order exactly and cannot create new common neighbors.
2. A common anchor and common opposite-side vertex for two distinct point
   slopes would force the common line slope to equal -i, where i is an
   anchor index. The dual calculation for two lines forces point slope i.
   Both are excluded. The anchor--outside cases reduce to injective affine
   functions with nonzero coefficients. The private row restriction only
   deletes possible anchor incidences. This checks every codegree case.
3. Every vertex has degree at least L. For independent B, two-term
   inclusion--exclusion gives |N[B]|>=t+tL-binomial(t,2). Convexity gives
   a^p-(a-t)^p<=p*a^(p-1)*t; the exact-order rounding costs at most one.
   The resulting expansion test holds simultaneously up to t=L, and no
   claim is made outside that growing range.
4. With d=r-1 zero roots per ordinary outside vertex, an exchange deleting
   z0 zero roots can fit at most z0*floor((z0-1)/(d-1))/d ordinary
   candidates when z0>0. This is the actual linear pair capacity on the
   deleted zero roots. It gives nonaugmentation for z0<d^2 and strict
   cardinal loss for 0<z0<=d(d-1), regardless of how many positive roots
   are removed. With z0=0, only disjoint root/representative swaps tie,
   retaining d>=2 old zero neighbors at each ordinary vertex. The primary
   and secondary scores therefore stay fixed.
5. The support concentration and two-color sampling calculation have the
   indicated asymptotic directions: m is of order a^p, j=a/r, each ordinary
   support product is r-1, and (x+(r-1)y)/r >= (xy^(r-1))^(1/r).

The available larger independent point side is essential. Its size is
at least Lq+q, eventually larger than a=rq. Thus a is the designated set's
cardinality and is **not** the graph's independence number. The construction
does not refute any theorem that assumes global maximum cardinality or
full alpha-critical minimality. It does rule out inferring bounded supports
from these local tests, even with growing minimum degree and expansion up
to L. This is the useful restriction it places on the proof search.

I independently replayed the single code block in the reviewed note. The
byte-exact output and its scope are recorded in
`asymmetric-barrier-finite-replay.json`. The small example verifies
incidences, codegree, support, minimum degree, and the explicit larger
independent side; it is not used as a proof of the asymptotic claims.
