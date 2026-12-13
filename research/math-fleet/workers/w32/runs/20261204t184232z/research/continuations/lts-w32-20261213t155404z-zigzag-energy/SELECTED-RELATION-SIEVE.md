# Averaging selected-prime relations too: height o(b^(3/2) sqrt(log b))

Research only; ordinary proof. This improves NEAR-FULL-SIGN-SIEVE.md. For the concrete zigzag and 36-point transported seed families, and arbitrary fixed-positive-density submasks as in that note, the same conclusions hold under

  log P = o(b^(3/2) sqrt(log b)).

Thus log K=log V+o(b) and K' >= n 2^(b/2-o(b)). The improvement comes from averaging the higher-order relations at selected primes as well as at unselected primes, rather than paying a separate square-root atom bound for every selected prime.

## Modified parameters and common estimates

Put f=max(1,log P/(b log b))=o(sqrt(b/log b)), h=floor(sqrt(b/log b)/1000), and Y=b^(h/4). Thus f/h=o(1), h^2=o(b), and h^2 log b<=b/10^6. Keep the same conditioned sign orbits and polynomial-height (now b^(4f)) group selection, discarding inadequate private blocks for order h. For the concrete alphabets the eligible nonzero list J has size s>=b/2 except exp(-Omega(b)) probability, by Chernoff. Each normalized norm of a retained group has log height O((f+1)log b); the stricter bad-prime set (at least s/h such norms divisible by p>sqrt(b)) has size O(h(f+1))=o(b/log b). All other split components have at least s(1-1/h) nonzero retained coefficients, except possibly one own selected group.

Apply the finite-field Halasz bound to all split primes in the union of the selected primes p>sqrt(b) (without a height cutoff) and the unselected split primes sqrt(b)<ell<=Y, outside the bad set. The number of selected primes in this range is at most 2bf. The sum of the reciprocal primes over this union is O(log Y + log(2bf+1)): use the harmonic bound for all unselected primes and the fact that a list of N distinct positive integers has reciprocal sum <=1+log N for selected primes. The number of components is at most 2(Y+2bf). With t>=s(1-1/h)-1>=b/4 for large b and M=t/(100h), the Halasz exponential term is bounded by exp(-b/(400h)), whose product with Y+2bf tends to zero: (h/4)log b <= b/(4*10^6 h).

## Selected primes: cancellation before testing relations

Let p belong to slot j of group r. If d_j is nonzero, the private component modulo the Gaussian prime over p dividing gamma_j is nonzero. Only the complementary component can vanish. Fix the sign of group r, so the remaining random sum uses the other groups. In that complementary component gamma_j is a unit. If d_j=0, divide the whole vector by gamma_j, as required by the definition of the reduced norm; now both components are tested, with group r again fixed. After division by gamma_j all omitted factors other than that one are units at p. Any additional omitted factors in the reduced norm can therefore be ignored for this prime test. The other groups' coefficients are their normalized group values times units, in the tested component(s).

For a signed 2h-tuple drawn from this nonzero list, group r is excluded. Let T be its set of active groups (nonzero net signed multiplicity), and let W be its Gaussian relation sum before the above division. If T is nonempty, W is nonzero by private-prime reduction exactly as in NEAR-FULL-SIGN-SIEVE.md. Factor out the product of gamma values of all slots outside T, leaving a nonzero Gaussian integer H_T. In the selected-prime test with d_j nonzero, this product is a unit in the tested complementary component because p is from the excluded group. In the test with d_j=0 we have already divided W by gamma_j, so the remaining product is a unit in either component. Thus a vanishing selected-prime relation in either permitted test forces p|N(H_T), not merely p|N(W). This is the same reduced-norm divisibility test as for unselected primes. Crucially no relation uses the own selected group, so a selected prime is never a factor of an active slot's private product in this argument.

The cleared nonzero relation norm has log height O(h(f+1)log b) uniformly, so any one nontrivial signed tuple contributes to O(h(f+1)) distinct primes >sqrt(b), counting selected and unselected together, and at most twice that many components. Conditional on the sign orbits, the different own-group fixed signs do not change the remaining coefficient list (only the center of the atom); the Halasz bound is uniform in that center. We can consequently sum the relation counts using all (2s)^(2h) tuples of the original retained list as an upper bound. The denominator ratio is bounded since

  (s/t)^(2h) <= (1-1/h-1/s)^(-2h) = O(1)

as h=o(s). The summed nontrivial relation contribution is O(h^(3/2)(f+1)/sqrt(b)). The trivial paired tuple count is <=(2h)^h s^h, as before; its total contribution is O((Y+2bf)(h/(2s))^h sqrt(h/b))=o(1).

## Conclusion

Including the bad primes, primes <=sqrt(b), and the negligible sign-list failure, the expected distinct split-factor count (selected at any size or unselected <=Y) is

  O(sqrt(b)+h(f+1)+h log b+h^(3/2)(f+1)/sqrt(b)+log(2bf+1)+1)
    = o(b/log b).

Here h(f+1)=o(b/log b), h log b=O(sqrt(b log b)) and the nontrivial term is O(b^(3/4)/(log b)^(5/4)). Apply the same deterministic Markov threshold T_b=o(b/log b) and support recovery. On any fixed support the large unselected factors >Y have total exponent O(b f/h)=o(b). All good-vector multiplicities per actual label are exp(o(b)), as previously. The uniform difference sampling proves the full-palette result, and the uniform ordered-pair sampling and local odd-representation bounds prove the arbitrary fixed-positive-density result. No independence across prime tests is used.

## Review

This modification requires removing the own group before counting selected-prime relations, and removing the absent digit's forced gamma factor before applying the atom bound. A naive application to unmodified W would incorrectly count forced divisibility at every selected prime. The common-factor identity above is what makes the averaged estimate possible. The cutoff and growing order obey the two finite-field Halasz parameter hypotheses with the absolute constant. The explicit small constant in h is used only to make the sum of exponential remainder terms negligible. These are ordinary family-specific arguments, reviewed by the author, not independent external review and not a formal proof of the root. The unrestricted high-height regime remains open.
