# Exact distances on every translate of a parabolic line

Fix n≥2, let Q=SL₂(ℤ/n)/{±I} with the registered rotation s and translation t, and take determinant-one matrices L,R mod n. For any cutoff M the algorithm computes, for every k mod n, the exact truncated distance

    min(M+1, |L t^k R|_Q).

A single pair of halfword enumerations supplies the entire n-coordinate vector. The finite group need not be enumerated. For a nonpure projective point the distance also gives the exact original signed distance of both lifts. Every projective spelling of such a point contains a rotation whose physical sign can be reversed at the same length.

## Primitive-row join

Let a=⌊M/2⌋ and b=M−a. Enumerate the marked integral projective balls of radii a and b, retaining the integral word length of each matrix. For a left halfword U form X=L⁻¹U. For an inverse right halfword W form Y=RW. Reduce mod n. Fix each matrix sign by choosing a representative of its bottom row up to negation. Match X,Y only when these bottom rows agree. If the top rows are (x₁,x₂) and (y₁,y₂), the exponent of their match is

    k = x₂ y₁ − x₁ y₂ (mod n).

Indeed X Y⁻¹ has bottom row (0,1) and determinant one, so it is precisely t^k. Thus U W⁻¹ = L t^k R and its length is bounded by the sum of the two lengths. Take the least sum at each k, assigning M+1 to unmatched exponents. Conversely split a quotient geodesic of length at most M after at most a letters so that at most b remain. Lifting its halves gives entries in the two integral enumerations. Their combined integral lengths cannot exceed the original word length, and their product supplies the same finite marked element. This proves equality, including when different integral entries coincide modulo n. Positive and negative primitive bottom rows coincide only for n=2, when the central sign is already identical.

The integral enumeration uses the [four-endpoint formula](integral-four-endpoint-distance.md). On the oriented edge with distances (x,y), adjoining the next upper positive shear changes the pair to (x+1,x+2). Adjoining the lower one changes it to (y+2,y+1). Starting at (1,s) and its reverse and branching until the smaller endpoint cost exceeds the radius enumerates precisely the integral halfball. The implementation enumerates 635,616 points through radius 24, 1,028,452 through 25 and 1,664,074 through 26. Matching uses a direct linked-list bucket per modular bottom row. At level 1105 and cutoff 50, 8,711,108 matched pairs recover every archived |t^k|, and 7,240,440 recover every |st^k|. The independently found maximum of |st^ks| is 48.

## Four consecutive comparisons in each of the 176 original signed upper tails

Take A_∞=I and A_i=t^i s. The line A_i t^k A_j⁻¹ consists of matrices sending the primitive vector A_j(1,0) to A_i(1,0), up to the common central sign in Q. Its positions of exact distance d give extra seeds in the upper-tail propagation at d. Unmatched exponents at cutoff M supply only the lower bound M+1. They enter odd-modulus propagation using that lower bound and never count as exact height seeds. The original positive and negative pure translations use their separate signed costs. Inversion and conjugation by diag(1,−1) preserve distance, and both marked signed lifts of a nonpure point have the same distance.

The [previous parabolic propagation](parabolic-propagation.md) gave all 176 final, penultimate and antepenultimate comparisons, and 162 fourth comparisons. Nineteen more fixed-line joins in total handle the remaining fourteen fourth comparisons and give an independent arithmetic penultimate certificate at n=1035. Each level needs at most three additional lines. At 1035 the single line A_{−2}t^k A_{−2}⁻¹ gives h₄₉≥24, matching h₅₀=24. At 1029 the three listed lines prove h₄₄≥12,278, compared with h₄₅=12,254. Thus

    h[D-4] ≥ h[D-3] ≥ h[D-2] ≥ h[D-1] ≥ h[D]

at every n=1025,…,1200 by explicit arithmetic and propagation. At n=1105 the third comparison uses the previously archived 34 literal signed geodesics of length 50. The known true coefficient at a rank being bounded enters only the after-the-fact verification. This finite statement leaves the unrestricted middle problem open.

## Reproduction

Run both checkers from the worker directory, passing an alternative row-fiber input directory when needed.

    node geometry/verify-parabolic-propagation.mjs
    node geometry/verify-primitive-line-join.mjs

The [results](primitive-line-join-results.json) give the selected chart lists, cutoffs, certified lower bounds and threshold coefficients. The line checker reconstructs 8,177 chart coordinates against exhaustive marked projective distances at every n=2,…,35. It then verifies the exact hashes of the seven original level packets, recomputes the nineteen joins, and checks every fourth comparison. Integer arithmetic in the implementation is exact for the recorded radii and moduli.
