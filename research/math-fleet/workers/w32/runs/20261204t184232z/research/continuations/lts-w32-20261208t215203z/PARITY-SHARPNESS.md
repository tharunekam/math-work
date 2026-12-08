# Parity sharpening, large-prime cutoff, and exact threshold sharpness

This supersedes the constants in LABEL-FIBER.md. Equal squared distances to an integer pin force N(b-c) even: N(b-c)=2(a-c) dot (b-c). The common alpha there has odd norm, so after dividing by alpha, the difference has even norm and is divisible by 1+i. Thus every actual fiber lies in a coset of (1+i)alpha Z[i], of norm 2qe/Z. The normalized diameter is at most D/sqrt(2qe/Z) (the earlier proof's equality for the diameter should read <=). The same perimeter argument yields, for every r>=2,

    2 e q <= D² Z,             r³ e q <= 512 D² Z.

In particular, e> XZ/2 implies a unique actual label. In a norm disk N(z)<=qT the threshold is e>2TZ, with Z<=T, improving the previous intrinsic conflict threshold 2TU². The edge-count conclusion in LABEL-FIBER.md holds with 512 instead of 1024 and the far cutoff XZ/2. No loss from translated masks or variation of pin multipliers.

## Primitive spectrum large-prime cutoff

In balanced disk masks of size n each, with K<n/2 actual labels, every prime p|q with p>2T² must divide all labels. Indeed p>T means no point is full at p (even the origin, if allowed, must be excluded for this particular disk corollary: assume 0<N(z)<=qT). Each point has one of two nonzero orientations. All opposing points in the other orientation give unique labels at a pin by e>=p>2TZ. If A contains both orientations, each class of B has size at most K, contradicting n>2K. Thus A uses a single orientation. Any B point of opposite orientation then has n unique labels, impossible. Therefore all mixed labels are divisible by p. The same argument generalizes with p>max(Z_max, X_B Z_A,max/2, X_A Z_B,max/2), without a radial budget, and with all nonzero-at-p pins. A primitive spectrum therefore forces p<=2T² in the disk model if K<n/2. This improves the earlier 2T³ cutoff. These are only necessary conditions.

## Sharpness of the injectivity threshold for genuine primitive balanced pairs

For any odd squarefree product q>1 of split primes choose t with t²=-1 mod q and a=(1,t). At every p|q, t±1 are nonzero. Choose 1<=s<q satisfying s(t-1)=2t mod q. Thus gcd(s,q)=1. Define

    a' = a + (q,-q),
    b  = a - (s,q-s),
    c  = b + (q,q).

Modulo each p, a,a' lie on the line y=t x, while b,c lie on y=-t x: t+s=-t(1-s) follows from s(t-1)=2t. They are nonzero since their coordinate sum is 1+t mod p, nonzero. Hence all four points satisfy q|N(z), are q-primitive, and the colors {a,a'}, {b,c} are disjoint. Each color has two distinct points. Direct expansion gives the complete mixed squared palette {k0,k1}, where

    k0=s²+(q-s)²,   k1=(s+q)²+s².

Each label occurs at both opposing points of its pin in the first color. k1-k0=4qs>0. Both labels are odd, gcd(k0,q)=1 and gcd(k0,s)=1, so gcd(k0,k1)=1. Every mixed label is coprime to q. Thus e=q, Z=1 at a, and D²=2q², giving exact equality 2eq=D²Z at a and a'. This shows the factor 2 in the injectivity threshold cannot be improved uniformly, even for a primitive balanced actual spectrum. It is NOT an asymptotic family in n and covers no prime block on mixed edges; it is only a sharpness example.

## Review and finite experiment

The coherent quotient grids choose 25 full-slot types per color across separated blocks, both colors via norm parity, with all orientations aligned (nonprimitive control), minimally flipped so every prime has some opposite-orientation mixed edge, or cyclically flipped in both blocks. All six noncontrol configurations have primitive gcd and every mixed pair covered in both blocks. The complete palettes are much larger than the target scale. There are real repeated labels, but almost none with e>1: just 9 such pinned fibers in the six primitive configurations. No asymptotic or growing-weighted-mass claim is made. The controls share a common ideal and do not claim primitive spectra. The separate dense stress masks deliberately do not require both-block coverage.

Independent Python integer replay from the exact coordinate generation confirms the JS palette statistics, diameters, pinned fiber counts and maximum ratios. The parity replay additionally checked actual oriented split residues and stronger parity thresholds. Across nine grids and three stress masks: 731025 complete mixed pairs, 574532 ordered collisions, 287266 unordered confinement checks, 73015 cube inequalities, 916117 oriented-residue checks, 6144 uniquely labeled far fibers. The six-prime finite-field check exhaustively groups all isotropic pairs for each isotropic pin; 1112180 unordered distinct equal-label pairs satisfy the zero-label classification and none have a nonzero label. The actual local Python source and receipt are archived; no external human review. New Lean interfaces are not compiled; they do not formalize the full lattice or perimeter theorem. No root checker or submission.
