# Parity improves the common-ideal threshold by a factor of two

Continue COMMON-IDEAL.md with the same notation. There is an exact extra positive integer factor in the diameter bound:
    J=(g/G)^2 (M/E).
It satisfies J>=2. In fact N(b-c) is even because N(b)-N(c)=2 a dot (b-c) is even and N(b-c)=N(b)+N(c)-2 b dot c. Since N(b-c)=g²M=G² E J and E,G are odd, J is a positive even integer. Thus
    (q/E) J <= F²(sqrt(V)+sqrt(W))² <= 4TF².
Consequently
    q/E <= 2TF² <= 2TU².
This supersedes the factor 4 in the general bound in COMMON-IDEAL.md (the equal-norm refinement q/E<=U is unchanged). In particular, all actual collision triples share a Gaussian factor of norm at least q/(2TU²); at a unit pin the actual intrinsic conflict of a colliding point is at most 2T. No claim that the factor 2 is optimal. The generation 72 example shows a lower limit of 1 for the best universal constant, as its intrinsic conflict/T tends to one.

The high-prime primitive-spectrum obstruction now holds with p>2T³, since such p exceed T and have no full positions. The same proof in UNIFORM-PIN-CAPACITY.md with R=2TU² gives
    K >= n - 9T 2^omega(Z) D_q(2TU²)
      >= n - 18 T² U^(5/2).
In particular for a unit pin K>=n-18T². A balanced sublinear-palette family must have T>=((1-o(1))n/18)^(2/9), or T>=sqrt((1-o(1))n/18) if a unit pin is present. These are uniform restricted-model obstructions, not a root solution.

The local independent Python extension replayed all 410052 actual equal-label triples in both colors of the five radial parity masks. It checked the positive even factor J, the refined inequality QJ<=4TF², and the strengthened uniqueness predicate at C(a,b)>2TU² on all mixed edges. The observed minimum J was 2 in every case. Strengthened far-edge counts (both colors) were 29104,174720,606816,191232,752544, respectively; each of these edges is uniquely labeled at its pin. Maximum observed Q/(2TU²) (unreduced numerator/denominator) was 13/24,17/56,65/128,5/16,17/32. These are finite experimental maxima, not a global bound beyond the proved inequality.

The two standalone Lean lemmas in CollisionParity.lean formalize the even norm identity and final real bound. They are not compiled. All source and receipts are research-only.
