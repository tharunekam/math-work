# Complete exclusion at −263 and the two remaining forms at +263

The [four-form reduction](reduction.md) leaves exactly two right hand sides at −263. Both normalized unit equations are impossible. For the form at h=1 the order-two ideal is certified nonprincipal in [b9176b70](https://github.com/tharunekam/math-work/commit/b9176b70382a3e64415d64ba9e05753c1e063dc9), and the corresponding certificate at h=36 is [f748aa56](https://github.com/tharunekam/math-work/commit/f748aa56a4bd2c7b61eca8961615c1042978bfce). The certificates check squared-ideal generators and independence of their square classes from the full unit quotient, using finite residue-field characters. Thus no odd integral point on the original surface has signed midpoint −263, at any height.

For +263, the two residual ideals are principal ([h=4](https://github.com/tharunekam/math-work/commit/d2d740cc487d777ca9177f419de4a9c42262627e), [h=9](https://github.com/tharunekam/math-work/commit/d3f38245718cddefc3df8a017022f78f0caeb889)). Each particular binary quartic equation U(s,t)=1 is already sufficient for a genuine 8782 witness. The explicit integral quartics A and sextics B in Plus263Reconstruct.lean satisfy the degree-twelve polynomial identity

$$1578(2B)^2+(U+2A)^3-(U+2A)U^2=(210768-2\cdot263^3+2\cdot263)U^3.$$

At any integral unit solution, the square-pyramidal indices are exactly 131+B, 131−B, and A. Their three integer cubic numerators sum to 52692, which is six times 8782. The proof uses no assumption on elliptic ranks, completeness of the supplied covers, or positivity of the indices in the sufficient direction. The two degree-twelve identities were independently expanded and matched over the integers when generating this source. The pinned Lean kernel status is recorded separately when available.
