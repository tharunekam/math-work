# Independent review of the stronger prime-support theorem

The original JSP-000550 / Erdos 677 problem remains open. This review concerns
one unbounded height range and a separate limitation of fixed prime bands.
The finite checkers support the implementation of the exact inequalities;
they do not replace the analytic or pigeonhole proofs.

## Statement and quantifiers

For some absolute d,rho>0 and C>1, for every sufficiently large integer k,
and all n>=0 and m>=n+k satisfying

    log m <= d (log k)^(3/2) / sqrt(log log k),

at least rho*k/log k primes in (k,Ck] divide a later entry m+j and divide no
earlier entry n+i. Thus even containment of the sets of prime divisors of
the two block LCMs is impossible in that range. No numerical d, rho, C, or
exceptional threshold is evaluated. Fixed lengths at arbitrary height are
not classified. Priority over other work is not asserted.

The frozen source is search2/original-prime-support/PRIME_SUPPORT.md, with
SUPPORT_SHA256SUMS digest
3ba5019b265b26ab8aa2462a5fdc386cad4c99c968e6c83b52ec9c3e40d31a13.
The root read the entire argument and independently checked the following
steps.

## Analytic estimate

Fix a prime band aP<p<=bP, with 1<=a<b<=2a. For |T|/P tending to infinity
and log|T| bounded by twice the displayed height scale, the average over
these primes of exp(2*pi*i*T/p) tends to zero. All uses have fixed Fourier
indices and fixed a,b; the band need not be uniform in an unbounded a.

There are three frequency ranges. Put F=|T|/P and L=log P. For
F<=(log P)^20, the strong prime number theorem and partial summation give
an oscillatory integral of size O(P/F), together with an error bounded by
P(1+F)exp(-c sqrt(L)). For larger F and |T|<P^(6/5), Theorem 9' of
Granville--Ramare bounds the von Mangoldt sum by a constant times
P*(P/|T|)^(1/4)*(log(16P))^(5/2). The endpoint hypotheses x>=y>=2x^(2/3)
hold eventually in this use. The lower cutoff makes this o(P).

For |T|>=P^(6/5), Lemma 5.1 with J=1 and epsilon=1/100 supplies the
error in each prefix count of primes with {T/p}<sigma, for fixed
0<sigma<1. This error is bounded, up to fixed constants, by

    [P exp(-c L^3/(log|T|)^2) + P^(1.51)|T|^(-1/2)] (log|T|)^4.

The second summand is at most P^0.91 times a logarithmic factor. Choosing
the absolute height constant d sufficiently small makes the full error
o(P/log P); retaining log|T|<=L^2 gives a safe logarithmic margin.
Subtracting two prefix counts gives uniform distribution on the fixed
band, and hence the desired prime average. In the first two ranges,
remove prime powers and use log p=log P+O(1) on the fixed band to pass
from weighted o(P) to the unweighted average. These operations do not
assume an unproved prime-gap estimate.

Primary statements were checked by the root against images rendered from
the coauthor's actual PDF, not against garbled OCR. The file is
https://ramare-olivier.github.io/Maths/granvilleramare.pdf, Git blob
220fea376ee12008f6628d3d93c929250eed5ee1, 380350 bytes, SHA-256
998c2c9f27b6aff2ea97e287be2edae2329672ee56f606eeb10a75727e61bb91.
The relevant pages are 6 and 18. The classical strong PNT is also stated
in Liu--Wu--Yang, https://arxiv.org/pdf/2105.10844. The explicit Corollary 2
of Granville--Ramare independently yields a smaller logarithmic range;
the original factor (log(16y))^(11/4) is retained. A later paper's omitted
factor is not used. The source note records the exact loci.

## From prime phases to separated blocks

The proof uses a subsequence contradiction. If m/k remains bounded, the
prime number theorem supplies a prime in the later block, above all
earlier entries. If n/k stays bounded but m/k diverges, take a fixed band
above the earlier block and use one-dimensional equidistribution.

When every fixed nonzero integer combination of m and n, divided by k,
diverges in absolute value, the analytic estimate gives two-dimensional
equidistribution. A fixed rectangle places a prime multiple in the later
block while keeping all multiples out of the earlier block.

The remaining case has D=vm-un bounded in units of k, where u>=v>=1 are
coprime. If u=v=1, choose the prime band above all positive cross
differences; any later prime multiple then cannot share an earlier
multiple. If u>=2, choose j with vj congruent to floor(u/2) modulo u,
and a short arc for the fractional part of -m/(up) near j/u. The arc
gives later residue less than k/p. The earlier residue stays strictly
between 1/4 and 3/4, whereas k/p is smaller. The proof's choice
C>=16(D0+2) and the written endpoints leave a positive exact margin.

Finally a contradiction sequence with candidate C_j=j and rho_j=1/j
proves that some fixed C and rho work for all sufficiently large k.
The fixed band extracted on a subsequence is eventually inside C_j k,
and its positive density exceeds 1/j. This establishes uniform existence
of the constants without pretending to evaluate them.

The actual root replay checked 135972 exact rational endpoint controls,
with least recorded positive slack 965/3168. It finished in 3.26055s,
with zero exit, empty stderr, and byte-identical frozen output. See
checkpoint13-replay/prime-support.receipt.json.

## Why a fixed prime band cannot settle every height

The independent packet search2/original-band-limit/FIXED_BAND.md has digest
6406a8b90daba69d0abd5630ad7a8c9fd8568265f41ca79d9cfca4cdb9ccda60.
For k>=1 and Y>=2, put s=pi(Y) and

    N=2*binom(5s,s)+1.

Among the first N aligned disjoint blocks of length k, two have equal
complete LCM valuations at every prime at most Y. For p<=Y the minimum
valuation floor(log_p k) is present in every block. The sum over the N
blocks of the excess valuation is less than 2N for each p. More than
half the blocks consequently have total excess at most 4s. The number
of possible excess vectors is binom(5s,s), so pigeonhole applies.

For any nonnegative window origin X, the modified count
N'=2*(binom(9s,s)+s+1) works. Discard at most s blocks meeting a prime
power above N'k, bound the remaining total excess by 4N's, and count
vectors of total at most 8s. The root checked both counting arguments,
including strict inequalities and the discarded exceptional blocks.
For a fixed C and Y=Ck this occurs by height k*exp(O_C(k/log k)).

This is equality of valuations only within the stated prime band, not
equality of the full LCMs. The four exact examples in the packet have
first distinguishing primes 23,43,53,73, all beyond their bands. The root
replayed the examples and 648 windows, including origin 2^200-1, in
0.58479s, with byte-identical output and empty stderr. See
checkpoint13-replay/band-limit.receipt.json.
