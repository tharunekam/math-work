# An arbitrary third coefficient on the five-prime S-unit alphabet

Let a<b be any two distinct coefficients in a positive integer triple, and let x run over six distinct positive integer arguments at which the three-factor product is square. At least one of the twelve positive rational numbers

    z_x = a(1+bx)/(b−a),       1+z_x = b(1+ax)/(b−a)

has a prime divisor greater than 11 in its reduced numerator or denominator. The conclusion holds for each of the three possible choices of the pair. The third coefficient can be any distinct positive integer. Its size, prime divisors, and position in the ordering are unrestricted.

More generally, for every fixed finite prime set P there are effectively only finitely many primitive triples on which three such P-smooth pairs of coordinates occur. Both assertions concern the marked destinations only; the source coordinate can have arbitrary prime divisors.

## From one smooth destination to two integer factors

Work with primitive models. Dividing a common factor from all three coefficients and multiplying every input by that factor preserves the displayed z and the integer factors. Put Z=1+z=N/D in lowest terms and O=b/(b−a)>1. Then

    u=Z/O=1+ax,       v=(Z−1)/(O−1)=1+bx=u(N−D)/(N−uD).

Thus 2≤u<N/D, v is an integer, and e=N−uD divides N(N−D). Indeed e divides u(N−D), and multiplying by D proves the last divisibility. Enumerate u directly or enumerate those positive divisors e. Each pair gives h=gcd(u−1,v−1), A=(u−1)/h, B=(v−1)/h. For a fixed normalized pair (A,B), the original h equals gcd(a,b)x. Hence six distinct inputs require six distinct values of h from this same finite set.

For six candidate h values let g be their greatest common divisor, t_i=h_i/g and d_i the squarefree part of (1+A h_i)(1+B h_i). If t=gcd(a,b) in an actual model then t divides g, and the normalized third parameter C=gc/t is a positive integer. A valid six-point chart forces

    1+t_i C=d_i y_i²     (i=1,…,6)

with positive integers y_i. C=gA would duplicate the first chosen coefficient. Common scale factors therefore introduce no exceptions at the last step. The identity u/v=e/(N−D) also shows d_i is P-smooth, since e divides N(N−D) and Z,Z−1 are P-units. The replay divides by all primes in P and independently checks the remaining cofactor is square.

For the general effective assertion, standard algorithms for the rational two-variable S-unit equation compute the entire finite set of z. The divisor calculation gives finitely many candidate triples of h. Three distinct linear forms 1+t_i C give the nonsingular integral cubic Y²=(d₁d₂d₃)∏(1+t_i C). Algorithms for integral points on an integral elliptic curve bound and enumerate C effectively. The monic integral conversion multiplies C and Y by the leading coefficient of that cubic. For each resulting rational coefficient ratio C/g, reducing its denominator gives the unique primitive coefficient triple. The original elliptic integral-point problem on each resulting fixed triple is itself effectively finite. [von Känel and Matschke, Algorithms for solving S-unit and Mordell equations](https://arxiv.org/abs/1605.06079) [Baker, Bounds for the solutions of the hyperelliptic equation](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/bounds-for-the-solutions-of-the-hyperelliptic-equation/11DFBD7521F4AE6888016B955C73089D)

## The full five-prime certificate

The first five primes give 379 positive rational z from the complete 190 primitive S-unit triples. Every input triple is regenerated and compared with the published count in the [parent packet](../SmoothOrbits.md). The divisor step finds 1,576 normalized height rows on 974 pairs. Exactly 37 pairs carry at least six candidate heights, giving 112,364 six-element subsets. A simultaneous necessary test modulo m uses all residues C and every residue d_i y² modulo m. The first failing moduli give the following partition.

| First obstruction | Number of six-element subsets |
|---|---:|
| 8 | 100,065 |
| 9 | 9,127 |
| 5 | 2,773 |
| 7 | 291 |
| 11 | 44 |
| All tested moduli survive | 64 |

The 64 possibilities are on (A,B)=(1,3),(1,7),(1,8),(2,5), with 7,28,28,1 possibilities, respectively. For each first pair of positive, distinct t_i,t_j the substitution H=2t_i t_j C+t_i+t_j gives

    H² − 4 t_i t_j d_i d_j (y_i y_j)² = (t_i−t_j)².

The replay selects three distinct square classes [t_i d_i], so the three pair fields are genuinely nonsplit and distinct. The [single-orbit exponent proof](../../../../projective-grids/SingleOrbitExponentBound.md) bounds the first field's exponent via the two differences using any three of the six heights. It needs two distinct real quadratic fields, and places no condition on d₁d₂d₃. The three pair fields here use sf(t_i d_i t_j d_j) explicitly. Extra heights increase the bit-length bound if necessary. All six simultaneous square conditions then filter every exponent on the first complete balanced norm-orbit list. The source uses the original Matveev bound. It does not use a cubic bound predicated on a square product. The field-selection indicators select an ordered pair; the recurrence and field parameters use its actual radicand and actual norm.

Across the 64 cases the original checker traversed 156 norm representatives and made 771,982 residue tests. Final index moduli have 73 to 88 decimal digits. In every case the entire surviving positive C-list is the singleton {gA}. Thus every six-set would duplicate a coefficient. The independently regenerated four-prime slice already excludes all 1,933 six-subsets locally, with 1,808 failures mod 8, 109 mod 9, nine mod 5 and seven mod 7.

Run `python3 replay.py` here for the complete native computation and equality check of all saved residue and Pell fields. Its modules beneath projective-grids are the existing unchanged repository verifiers.