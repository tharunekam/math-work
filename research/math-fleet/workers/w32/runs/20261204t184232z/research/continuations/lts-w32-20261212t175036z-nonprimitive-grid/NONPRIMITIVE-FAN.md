# Nonprimitive reciprocal fans: exact paired collapse, ordinate-denominator obstruction

Research only. The balanced Erdos661 root remains open. This construction differs from the earlier primitive-denominator reflection theorem: the radial integer factors are permitted to share all of the primitive coordinate numerator.

## Construction

Let Q be a positive odd squarefree product of k distinct split primes and choose a Gaussian factor above each prime. Products selecting one of the two conjugates at every prime have norm Q and primitive integer coordinates. Unique factorization implies that the 2^k words are distinct modulo units. Taking absolute coordinate values identifies exactly conjugate pairs (up to a unit), so there are h=2^(k-1) positive pairs (x,y) with x^2+y^2=Q, all in one fixed coordinate parity class. Neither coordinate vanishes, and x is distinct for each pair since y>0 is determined by x.

Choose any set J of m distinct positive integers and let L be their lcm. For each j in J and each pair set t=L*x/j, a positive integer, and use the reciprocal denominator t(x-iy). After similarity scaling by LQ the point is

    (j, j*y/x).

Reflect across the vertical axis for the second color, obtaining (-j,j*y/x). Both colors have exactly n=m*h distinct points, are disjoint, and have matching pointwise radii. The paired squared distances are exactly (2j)^2: just m labels, each attained h times. This escapes the primitive projection theorem through the nonprimitive t. It permits unbounded h and arbitrary input split-prime blocks, but input Q is not a certificate of a genuinely active CRT period after similarity normalization.

## Actual denominator decoding (arbitrary rational ordinates)

Let a=(a0,b/w) be a pin, a0 integer, w>0 and gcd(b,w)=1. Let the target have integer abscissa and reduced ordinate c/v, v>0. Write the reduced vertical difference as d/q with q>0. Its squared Euclidean distance is X^2+d^2/q^2, with X integral, so its reduced rational denominator is exactly q^2: gcd(d,q)=1 implies gcd(X^2 q^2+d^2,q^2)=1. This includes d=0, q=1. Thus q is recovered from the ACTUAL squared label.

A common denominator of either two of b/w,c/v,d/q is a common denominator of the third, since the fractions are related by addition/subtraction. Hence

    lcm(v,w)=lcm(q,w)
    v/gcd(v,w)=q/gcd(q,w).

Equivalently, at a prime with e=v_p(w), if v_p(q)>e then v_p(v)=v_p(q); if v_p(q)<e then v_p(v)=e; if equal, v_p(v) can be between 0 and e. This last range is a necessary possibility, not an existence claim.

Partition arbitrary opposite fan targets into classes by E=v/gcd(v,w), using the REDUCED ordinate denominator v (after cancelling j against the slope denominator). The actual squared-label sets of distinct E classes are disjoint. For each class let n_E count its points and C_E count its distinct rays through the origin. A circle at the pin intersects a nondegenerate ray at no more than two points, so

    K >= sum_E ceil(n_E/(2*C_E)).

For distinct primitive slope denominators x and row multipliers coprime to x, v=x. All possible x in a fixed E class are E*d for d dividing w (not all such divisors are eligible). Therefore C_E<=tau(w), giving K>=n/(2*tau(w)). With arbitrary row multipliers j, x=v*g where g=gcd(j,x); if U is the union of divisor sets of allowed j, C_E<=tau(w)*|U|. These bounds concern actual palettes, not candidate residues.

For an integer-ordinate pin (w=1) and coprime row scales, the bound is n/2. This is not an empty regime even with arbitrarily separated prime blocks: choose even Y by CRT with Y^2=-1 modulo every desired split prime and set Q=1+Y^2. All odd prime factors of Q split; prime powers may be used with all their powers on one Gaussian side. The primitive orbit contains the point (1,Y), after selecting the parity class with odd x, and has arbitrarily many orientations as the specified primes grow. Choose row scales 1 mod the lcm of all primitive x. The pin at j=1 has w=1, and all other reduced slope denominators survive. Thus this version cannot attain the root rate irrespective of weighted prime mass. No claim that all Q are squarefree in this CRT variant.

## Physical normalization check

For J containing 1 and 2, let D=lcm(x), and scale the fan by D. The resulting integer points have x-coordinate jD and y-coordinate j*y*D/x. Their complete reflected palette has gcd dividing 4D^2 because it includes the paired distance (2D)^2. For every p|D take a slope denominator attaining the maximal p exponent. Its y*D/x is a p-unit by primitivity. The mixed edge between row 1 and row 2 of that ray has squared norm 9D^2+(yD/x)^2, not divisible by p. Thus no prime of D remains in the spectrum gcd. If D is odd, the same edge is odd or 2 mod 4, so the gcd is at most two; if D even, gcd one. This is an exact normalization statement, not a proof of small physical radius relative to a genuinely active split-prime period. In fact the abscissa scale alone is D. Do not count primes in an arbitrary reciprocal scaling factor as active.

## Complete experiments

The committed fan.js enumerates actual Gaussian words, then all mixed squared distances for vertical reflection, antipodal reflection, and horizontal reflection. The controls have exactly the same pointwise endpoint radii and cardinality. The independently executed replay.py scans x by integer square roots instead of multiplying Gaussian words and computes reduced rational squared labels by lcm arithmetic rather than scaled Cartesian coordinates. Both methods verify 1,375,920 mixed edges and the exact ordinate-denominator/excess identities; the 54 configurations (18 parameter sets x three symmetries) agree in every reported field. All pins are injective; 51 spectra have gcd 1, and the three remaining antipodal controls have gcd 13. Every vertical-reflection configuration has exactly m paired labels. 10 of 18 improve over both controls, one ties the better control and seven lose to the antipodal control. Largest n=512, h=64, m=8: K=130824 vs antipodal 129984 and horizontal 131328. Thus a 64-fold paired multiplicity is not whole-palette compression.

The Python source was executed locally with SHA256 703d6960331a6a31235ff5aa9b29958baf27910c9e5d4ea63992923f6496524f, and output SHA256 63dceb143246c6e57bb62bddd28aa15459cbeb2a199dbbf1bb99dc4133c0bcb3. Source and result bytes are checked against Git blobs separately. The same worker performed both implementations and ordinary proof review; no external reviewer, no uniform asymptotic claim from finite examples, no genuine subperiod assertion, no global optimum. Lean interfaces are research-only, not the full theorem. Preserve epsilon/H against the larger-side scale and exact filing order.

## Next direction

The exact excess partition suggests masks with large groups of slope denominators whose factors overlap with every occupied pin denominator, and genuinely many shared labels across different rays. Merely enlarging the nonprimitive factors, collapsing paired labels, or supplying more inactive primes cannot establish the root. A different family with integer abscissae and deliberately correlated reduced denominators might escape the bound if every pin has many eligible divisor choices; the choices alone are insufficient, as the all-injective experiments illustrate.
