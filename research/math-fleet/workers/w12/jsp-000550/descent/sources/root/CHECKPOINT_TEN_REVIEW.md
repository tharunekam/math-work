# Checkpoint ten: complete exclusion of coefficient-two root class four

For equal LCMs of centered length-five positive blocks with F(y)=2F(x), the
homogeneous sextic root class cannot be 4 in the established ordering. This
exclusion holds at every height. The prior root descent left classes 4 and 7;
class 7 remains open and contains the genuine overlapping centers (7,8).
Thus this is a complete root-class subcase, not the complete coefficient-two
case or the original arbitrary-length conjecture.

The checked primary proof is
[TWIST4_EXCLUSION.md](sources/general/ratio2/twist4-certificate/TWIST4_EXCLUSION.md).
The separate mathematical review is
[INDEPENDENT_REVIEW.md](sources/c/ratio2-twist4-review/INDEPENDENT_REVIEW.md).
Both source packets are frozen and all files listed by their manifests are
preserved. Exploratory files outside those manifests are not proof inputs.

## Why the local calculations cover global candidates

The rational genus-two Jacobian has rank four. The three finite control classes
generate its dimension-three fake descent image; the difference of the two
infinities supplies the true kernel. The four classes therefore generate
modulo every power of two. The independent local-three computation exhausts
the full quotient image and checks the three global root-field square identities.
The reduction at seven has order 143, so there is no rational three-torsion.
Across the eight selected good primes, the four generator images have no
nonzero common coefficient kernel modulo three. They therefore generate
modulo three as well. The same coefficient vector modulo 24 is valid at all
places. No global rank bound for the degree-fifteen elliptic curve is assumed.

The compatible normalized half in every complementary quartic has Kummer
coordinate represented by a rectangle of four sums of the same six root-field
square roots. The primary reviewer expanded the halving identity and the
tagged-pair resultant. It is essential to use the same conjugate square roots
at every flag. The independent implementation propagates signs by Frobenius
and checks that its partitions cover all 45 flags at every prime.

At two, exhaustive binary lifting gives 128 signed center disks. The independent
review reconstructs them by direct enumeration. Exact root-error and disk-error
bounds make the computed marked-field squareclasses constant throughout every
disk. Native root-digit enumeration and the polynomial resultant independently
reproduce those classes. The reciprocal disks are excluded; the finite disks
leave matching masks 10018860 and 11043092.

The two abelian logarithms are computed by translation to smooth local divisor
charts and integration of invariant differentials. The primary calculation
uses multiple 288 and a binomial series. The independent calculation uses
multiple 864, different reference points, different lifts and a differential
equation recurrence. The rigorous truncation estimates exceed the required
precision, and the integrals are constant modulo 128 on each signed disk.
Both computations agree on all four generator pairs and all 128 point rows.

## The finite contradiction and independent checks

After the dyadic logarithms, each mask permits 5,184 coefficient tuples modulo
24. At each good prime, the flags and the complete two- and three-primary
Jacobian images must be compatible at one signed point. Matching different
points or opposite signs across the two primary conditions is not allowed.

| Last prime | Mask 10018860 | Mask 11043092 |
|---:|---:|---:|
| Dyadic starting set | 5,184 | 5,184 |
| 17 | 1,728 | 1,728 |
| 53 | 576 | 576 |
| 59 | 192 | 192 |
| 61 | 96 | 96 |
| 127 | 16 | 32 |
| 367 | 8 | 32 |
| 823 | 0 | 8 |
| 853 | 0 | 0 |

The independent checker uses a different branch root and an unscaled odd
hyperelliptic model, its own Cantor arithmetic, independent curve counts over
the base field and its quadratic extension, and the full joint primary subgroup
quotiented directly modulo 24. It reproduces every row above. The known base
and nonbase controls pass all eight good-prime flag tests. Positive controls
also verify the native dyadic square-root and resultant computation.

The primary agent actually ran both complete source-only replays. Every process
exited zero with empty stderr. The producer output was byte-identical to its
frozen JSON receipt; the independent output was byte-identical to its frozen
verification text, after its own exact checks of regenerated arithmetic files.
The root receipts bind source and dependency hashes before and after execution.
This is a mathematical/CAS proof, not an end-to-end Lean formalization.

## Scope, replay, and next work

All 28 previously checked Lean research sources and the complete coefficient
cases 4/3 and 3 are unchanged. The all-length bounds and coefficient-twelve
global-gap analysis from checkpoint nine are retained. The checkpoint-nine
publication receipt records its 76 changed blobs and ten exact content readbacks.

From the primary certificate directory, run `python3 replay.py --gp /path/to/gp`.
For the rank computation alone, the canonical source is the `local.gp` in that
same certificate directory. From the independent review directory, run its
`replay.py` with the same argument. Use PARI/GP 2.17.2 and Python with NumPy,
keeping the frozen relative field-model paths. The source-only archive follows
the previous seven archives. No external paper text or runtime binary is included.

The coefficient-two worker continues on root class 7. The independent reviewer
has taken the separate coefficient-six obligation, preserving its known
overlap (3,4). The other research worker develops the original all-length
product-correlation argument. All remain within the same w12 original claim.
There is no complete Justin submission, acceptance, prize or upstream merge.
