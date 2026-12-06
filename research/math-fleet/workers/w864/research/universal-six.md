# Six-factor normalized universal Carmichael templates and quartic shifts

For a primitive tuple of six distinct positive integers a_i, put S=sum a_i and P(t)=prod(1+a_i t). The templates studied here are exactly those with a_i | S for each i. They include every six-factor positive, distinct Chernick-style universal linear template for which all divisibilities a_i t | P(t)-1 hold identically after t is rescaled by a fixed common multiple: necessity follows by setting the rescaled indeterminate to zero after division by t, in the formulation where the primitive slopes satisfy the divisibilities themselves. More precisely: after substituting t=M u it suffices that a_i divides S, and this is necessary if the divisibilities hold at every integer multiple of some M (use u a multiple of every a_i). No condition is placed on primality in our exclusions.

Put d_i=S/a_i. Then sum 1/d_i=1. Sorting the six distinct denominators, the next denominator v for the remaining sum n/d with m terms satisfies d/n < v <= m d/n when m>1. The last term is forced. Conversely a denominator solution yields primitive slopes lcm(d_i)/d_i. There are 2320 such tuples; the largest S is 3263442. An independent all-BigInt recursion reproduced every tuple.

Write P(t)-1=t J(t), with J(0)=S. If this is a fourth power k^4, every prime of t prime to S has valuation divisible by four because gcd(t,J(t))=gcd(t,S). Write t=s x^4 with s fourth-power-free, all its prime divisors dividing S; then x|k and (k/x)^4=s J(s x^4). We tested all 784864 pairs (template,s). For 780788 of them one fixed modulus already excludes a fourth power for every x. On the remaining 4076, the exhaustive sieve at 1<=x<=100000 found no solution. It visits 35934759 primary admissible residues; none survives all subsequent modular tests. Thus t<=10^20 is excluded for every template regardless of primality. Reproduction: node six.js 0 2319 100000.

For the 475 templates with square-leading coefficient the exclusion holds for every positive t. Write P-1=A t^6+B t^5+C t^4+D t^3+E t^2+F t with A=a^2. Matching the first four coefficients gives rational Q=a t^3+b t^2+c t+d. Let n clear denominators, R=nQ, r3=na. Then U=n^2(P-1)-R^2=u2 t^2+u1 t+u0 is computed exactly and never the zero polynomial on these inputs. At any sufficiently large integer t, R>=0, U is nonzero, and |U|<r3 t^3. Explicitly it suffices that t exceeds (i) the sum of absolute lower coefficients of R divided by r3, (ii) the sum of absolute coefficients of U divided by r3, (iii) a Cauchy bound for the roots of U. For t>=1 positivity of P-1 gives n sqrt(P-1)>=r3 t^3. If P-1 were a perfect square then |n sqrt(P-1)-R|=|U|/(n sqrt(P-1)+R) would be a nonzero integer strictly smaller than 1. Using the exact integer thresholds, all 1106 locally surviving (template,s) in this subfamily require at most x=3425; these are included in the finite scan above.

The independent verification computes P(t) by multiplying the original factors for each of 2320 tuples and t=1,...,128, testing by binary fourth root: zero exact powers in 296960 direct tests. The modular sieve retains a separately manufactured positive sextic with six positive linear factors at t=1, k=439778051. Six further positive test polynomials with varied s and x agree with direct search at every x up to 20.

The 1845 other tuples have only the stated finite exclusion. The original base-three pseudoprime question also includes non-Carmichael composites and unrestricted factorizations.

## Standalone files

- six.js 03e3f25c28658451b72de2134d96f1dd1f47c46b
- verify-six.js 574de322954b6a16f25db128f8a2801db1418141 (node verify-six.js six.js)
- summary.json aae42ddba8d5cdd2b3dcce9683518b394cae53df
- disjoint command receipts for the 2320 template indices in increasing order: a8afb0c332237ebd81c79c0f23a119b7e40f0a73, a3413beb7f550df7194fb570e37be0e019a6aa3c, 6b4c854e64aec9209d6c84012b4e9e3043ed1c07, 2c5912d95c2dc546e96e95e3357beb104efcc7cf, 5218bfc4aa951a1b77dd32bc15ff5c96d526b15d
