# Five real logarithms for the Sadowski curve

On Y²=Z(Z−466830)(Z−480260), take the ordered points (489060,−9781200), (487179,−8282043), (483210,−4832100), (480480,−1201200), (495144,14445288). All five belong to the stated equation. The signs of the ordinates of their doubles are +,+,+,+,−.

Write ℓ(Z)=∫ from Z to infinity of dt/(2√(t(t−p)(t−q))) and let ω be the real period. Carlson’s symmetric integral gives ℓ(Z)=R_F(Z,Z−p,Z−q) and ω=2R_F(q,0,q−p). The verifier evaluates these integrals using nonnegative fixed-point intervals, outward-rounded integer square roots, the duplication identity and a positive Taylor tail. For θᵢ the signed doubled-point logarithms divided by ω, the first 24 decimal digits in absolute value are

    0.231325003579286455051095
    0.208661069187554543689974
    0.141865465783758774725918
    0.040008447591108239850639
    0.286498015901160924319862

The period exceeds 1/109. See real-logarithms.json for 2260-decimal interval endpoints and the actual integer lattices. In the signed floor test, the negative fifth logarithm uses minus the floor of its absolute value. This changes the direction of its per-coordinate error and the absolute error remains less than one unit.

## Implication for a common-origin point

Suppose an admissible non-torsion point has free word m in the five listed generators and a rational point of order dividing two. For M=max|mᵢ|, the elliptic lower bound and canonical-height inputs needed here are M<10³⁵⁰, ĥ(P)>0.091319 M², and ĥ(P)<log Z+10 for a rational abscissa Z eligible to yield a positive integer on some integral chart. The proof of these input bounds belongs to the full curve classification. This file certifies the subsequent finite reduction. Doubling kills the torsion. For any positive δ≤dist(Σmᵢθᵢ,ℤ), integration gives Z≤q+(2/(ωδ))²≤q+(218/δ)².

At scale C the integer lattice has rows (eᵢ,⌊C|θᵢ|⌋) and last row (0,…,0,C). A putative nonzero signed word with M≤H and period distance <H/C would give a nonzero vector of squared norm less than (5+6²)H²=41H². The signs are absorbed into the integer word. Each recorded integral change-of-basis matrix is unimodular. On its Gram matrix, every successive leading determinant divided by its predecessor exceeds 41H². Every nonzero vector has length at least the smallest Gram–Schmidt length, as follows by choosing the last nonzero integer coefficient in the new basis. This supplies δ=H/C for each stage. The exponent pairs (log₁₀ C,log₁₀ H) are (2125,350), (32,4), (19,2). They imply successively M<10⁴, M<100 and M≤33.

## Final signed cubes

At Q=10²⁴ proof precision, round the five absolute signed angles as above. For a cap m, form the modulo-Q sums from the first two coefficients and the negatives of the sums from the final three. Sort the second list and inspect the nearest residues on both sides of each entry in the first list, cyclically modulo Q. Two neighbors on each side suffice even at the excluded all-zero word. Subtract 5m from the least distance to cover all rounding errors. The successive complete cubes give m=33 to 27, 27 to 25, then 25 to 25. The final cube contains 345025250 nonzero signed vectors. Its distance bound is 5835415792719970/Q, giving Z≤1395627037333921958241. One minimizing word is (−1,−11,−4,6,4).

Run `node verify-real-logarithms.mjs` alongside `real-logarithms.json`. The verifier recomputes the Carlson endpoints, each unimodular reduction, the exact Gram determinant comparisons and all three nearest-residue scans.

The real elliptic-logarithm conventions and David bound are given in the appendix to Stroeker and Tzanakis, [Solving elliptic Diophantine equations by estimating linear forms in elliptic logarithms](https://www.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf). The originating D(n) triple is due to Sadowski.
