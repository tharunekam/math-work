# Fixed-cardinality subset concentration and microcanonical local limits

w48, Erdős 41. Written mathematics, not a pinned Lean receipt. This extends the independent-driver concentration and fixed-order local limit in NativeGridAnticoncentration.md, GrowingBlockMatroidConcentration.md and UniformHighOrderRepresentation.md to sampling WITHOUT replacement, including positive fractions of one and the same actual parent. It also gives uniform conditional inclusion laws for exact sum fibres.

## 1. A size-uniform near-peak estimate

Let A be any n-element integer B3 set (ordinary triples with repetitions), n>=3, and F(x)=n^(-1) sum_{a in A} exp(2 pi i a x) on the circle T. Exact triple uniqueness gives integral |F|^6 <= 6/n^3. Define
    d(x)^2 = 1-|F(x)|^2
           = (1/(2 n^2)) sum_{a,b in A}|exp(2 pi i (a-b)x)-1|^2.
Thus d(x+y)<=d(x)+d(y), by the coordinate triangle inequality for unit phases followed by Minkowski. Write T_s={x:d(x)<=s}. For 0<s<=1/4 put m=floor(1/(2s)). Then mT_s is contained in T_(1/2). The circle sumset inequality gives
    min(1,m measure(T_s)) <= measure(T_(1/2)) <= (64/27)*6/n^3 < 1.
For clarity this circle inequality follows from the standard prime-order Cauchy-Davenport theorem: intersect T_s with successively finer prime grids; its m-fold grid sum is contained in T_(1/2). The two level sets are finite unions of intervals and isolated points (nonconstant trigonometric polynomial), so their grid proportions converge to their Haar measures. Divide the iterated Cauchy-Davenport inequality by the prime and pass to the limit, with fixed s and m. Therefore
    measure(T_s) <= 60 s/n^3.                                      (1)
The constants do not depend on diameter, gcd, or position of A. In particular this is a global near-peak distribution bound, not an assumption of principal-only peaks.

For h>=12, outside T_(1/4), |F|^h <= |F|^6 (15/16)^((h-6)/2). Inside, |F|^h <= exp(-h d^2/2). Using (1) and layer cake, the inside integral is bounded by
    integral_0^infinity h s exp(-h s^2/2) * measure(T_min(s,1/4)) ds
    <= (60/n^3) integral_0^infinity h s^2 exp(-h s^2/2) ds
    = O(n^(-3)/sqrt(h)).
The outside term satisfies the same bound. Enlarging a universal constant for 6<=h<12 gives
    integral |F|^h <= C/(n^3 sqrt(h)), h>=6.                     (2)
No new assumption on a hypothetical parent has been introduced.

## 2. Exact fixed-size subsets, all sizes

Let U be uniform on all k-element subsets of A, and write S=sum(U), j=min(k,n-k). For every 3<=j<=n/2,
    sup_z Pr(S=z) <= C/(n^3 sqrt(j)),                            (3)
with an absolute C. This also bounds arbitrary finite target sets T by C |T|/(n^3 sqrt(j)). We prove for k=j; complements reflect the law without changing its peak.

For 3<=k<=5, condition on k-3 of the ordered distinct choices; the last three are a uniform unordered triple of the remaining n-k+3 sites. Its sum determines that triple. Since k<=n/2, its atom is O(n^-3). For 6<=k<=sqrt(n), independent uniform k draws have each sum atom at most (2), and the probability they are all distinct is >=1-k(k-1)/(2n)>=1/2. Conditioning on distinctness gives the bound.

For k>sqrt(n), take independent Bernoulli variables I_a of parameter p=k/n<=1/2. Set K=sum I_a, V=sum a I_a and v=n p(1-p)>=k/2. Conditional on K=k the selected subset is uniform. Fourier inversion on T^2 bounds
    Pr(K=k,V=z)
    <= integral_T integral_T exp(-v(1-Re(exp(2 pi i t)F(x)))) dt dx.     (4)
Indeed |1-p+p exp(i y)|^2=1-2p(1-p)(1-cos y), so the product is bounded using 1-u<=exp(-u). Let r=|F(x)|. For r>=1/2 the integral over t is at most C v^(-1/2) exp(-v(1-r)), using 1-cos(2 pi t)>=8||t||^2. For r<1/2 it is at most exp(-v/2). The binomial mode is k (check successive ratios), and Chebyshev gives mass >=3/4 in an interval with <=4sqrt(v)+1 integer positions, hence Pr(K=k)>=c/sqrt(v) for v>=1. Thus the conditional peak is at most
    C integral_{r>=1/2} exp(-v(1-r)) dx + C sqrt(v) exp(-v/2).
On T_(1/4), use 1-r>=d^2/2 and (1) as above. On its complement with r>=1/2 use measure <= 384/n^3 by the sixth moment and 1-r>=1/32. The integral is O(n^-3/sqrt(v)). For the last term note n<4v^2 and k<=2v, so n^3 sqrt(kv) exp(-v/2)<=64 sqrt(2) v^7 exp(-v/2), which is absolutely bounded. This proves (3).

Consequently the number of distinct k-subset sums is >=c n^3 sqrt(j). For a cubic-size pool of diameter <=D n^3, the fraction of ANY family of k-subsets lying in a fixed-width O(n^3) sum palette, relative to the full slice, is O_D(j^-1/2). This applies to adaptively chosen families, or any conditional law whose density relative to the uniform slice is bounded by a constant. It does not assume independent driver axes. The same bound holds for a uniform permutation of two distinct integer coefficients on the sites, since its total is a translate and nonzero integer dilation of a subset sum. For a permutation of many prescribed coefficient classes, condition on all classes except two: on their union one obtains (3), with n the union size and j the smaller class size. In particular two classes of total size comparable to the old pool and diverging smaller size give vanishing occupancy in a cubic-width palette.

The order n^-3/sqrt(j) is sharp in general. For a cubic-size finite B3 donor, the variance of S is sigma^2 k(n-k)/(n-1), where sigma^2=n^(-1) sum(a-mu)^2 (the elementary distinct-indicator covariance identity). Chebyshev puts a fixed mass in an interval of width O_D(n^3 sqrt(j)), so one atom attains Omega_D(n^-3/sqrt(j)). This is a finite sharpness result, not an infinite counterexample.

## 3. Gaussian local limit for the entire growing slice

Assume a family of n-element B3 rows of diameter <=D n^3 and, for every u>0, a uniform rho_u<1 eventually satisfying |F(x)|<=rho_u for u/n^3<=||x||<=1/2. This is exactly the principal spectral-gap hypothesis used in UniformHighOrderRepresentation.md; that manuscript obtains it by bounded tagging of any hypothetical bounded-cubic parent. Here it is a hypothesis; no claim that every untagged B3 family has it. Write mu=mean(A), sigma^2=population variance. Triple counting in an interval gives c n^3<=sigma<=D n^3 for all sufficiently large n (the earlier manuscript gives the absolute lower constant). Alternatively, Chebyshev puts at least n/2 sites within 2sigma of mu, and their triple sums require cubic interval length.

For every growing j=min(k,n-k)->infinity, set v=k(n-k)/n. Uniformly for every integer z, the uniform k-subset law satisfies
    sigma sqrt(v) Pr(S=z)
      = (2 pi)^(-1/2) exp(-(z-k mu)^2/(2 sigma^2 v)) + o(1).      (5)
The o(1) is uniform over the indicated family and k as n,j tend to infinity. Complementation reduces to k<=n/2. The exact variance differs from sigma^2 v by the factor n/(n-1).

For k<=n^(1/3), use the independent-draw uniform local limit proved in UniformHighOrderRepresentation.md. The error made by removing repeated draws is pointwise small, not just small in total variation: by a union bound over equal-position pairs, the joint probability of any repeat and target z is at most
    binom(k,2) / n * sup_y Pr(sum of k-2 independent uniform draws = y).
After imposing one equal pair, its common value is uniform and the remaining draws are independent. By (2) this is O(k^2/n)/(n^3 sqrt(k)) once k>=8. The distinctness normalization is 1+O(k^2/n). Thus the replacement error, after scaling by sigma sqrt(k), is o(1). Since v/k=1-k/n tends to one, the Gaussian formula remains uniform in z with v in place of k.

For k>n^(1/3), use the Bernoulli joint inversion for (K,V) from section 2. Let x be the spatial frequency and translate the count frequency to t'=t+mu*x modulo one. This change preserves the integral even if mu is not integral; the integrand before centering is periodic in t. Fix u>0 so small that |(a-mu)x|<=1/8 for all sites when ||x||<=u/n^3. On the spatial complement the absolute integrand is <=exp(-v(1-rho_u)), hence negligible even after multiplying by sigma v=O_D(n^3 v), because v>=k/2>n^(1/3)/2. On the central arc, for ||t'||<=1/4, all phases t'+(a-mu)x are in [-3/8,3/8]; their sum of squares is n(t'^2+sigma^2 x^2). The same characteristic-function estimate gives a Gaussian majorant exp(-8v(t'^2+sigma^2 x^2)). For ||t'||>1/4 the phases are at distance at least 1/8 from integers, giving exp(-c v), with spatial arc width O_D(n^-3). This part too is negligible after joint scaling.

On the central rectangle put u'=2 pi sqrt(v) t' and w=2 pi sigma sqrt(v) x. The centered Bernoulli logarithm has the Taylor expansion
    log(1-p+p exp(i y))-i p y = -p(1-p)y^2/2 + O(p |y|^3),
uniformly for 0<=p<=1/2 and small |y|. This follows by differentiating the logarithm three times near zero, where its denominator is bounded away from zero and every derivative numerator is O(p). Here y=(u'+w(a-mu)/sigma)/sqrt(v). On compact u',w the sum of the cubic errors is O_D(v^-1/2), since n p<=2v and the standardized sites are uniformly bounded. The summed quadratic term is -(u'^2+w^2)/2 because the centered standardized population has mean zero and variance one. The centered count target is k=np, and the spatial inversion contributes only exp(-i w (z-k mu)/(sigma sqrt(v))). Gaussian domination and growing rescaled rectangles therefore yield, uniformly in z,
    sigma v Pr(K=k,V=z)
       = (2 pi)^(-1) exp(-(z-k mu)^2/(2 sigma^2 v)) + o(1).
(The Jacobian is (4 pi^2 sigma v)^(-1).) The binomial point probability at its mean is (2 pi v)^(-1/2)(1+o(1)) uniformly as k,n-k tend to infinity, by Stirling. Dividing gives (5). This proves the full range of growing subset sizes, not just each fixed order followed by a separate limit.

## 4. Exact-target fibres retain small prescribed membership patterns

Fix a tagged family as in section 3, a bounded standardized target |z-k mu|<=L sigma sqrt(v), and disjoint sets P,Q of prescribed sites, with |P|+|Q|=r=o(sqrt(v)). Condition on P included and Q excluded in the uniform slice. The remaining sample is uniform of size k'=k-|P| from A'=A minus (P union Q), and its target is z'=z-sum(P). For k' and n'-k' diverging, (5) still holds uniformly: removing r=o(n) sites changes F by O(r/n), and hence preserves the uniform spectral gap outside any fixed u/(n-r)^3. The diameter bound remains cubic in n-r. The mean changes by O_D(r n^2); the population variance changes by O_D(r n^5), as follows by bounding removed first and second centered moments using the original diameter. Thus sigma'/sigma=1+O_D(r/n), v'/v=1+O(r/v), and
    |(z'-k' mu')-(z-k mu)|=O_D(r n^3)=o(sigma sqrt(v)).
Both Gaussian masses in (5) stay bounded away from zero on the standardized scale and have ratio 1+o(1). Bayes then gives
    Pr(P included, Q excluded | S=z)
      = (1+o(1)) Pr(P included, Q excluded)
      = (1+o(1)) binom(n-r,k-|P|)/binom(n,k).                     (6)
The relative error is uniform over all prescribed P,Q of the stated size, even chosen after seeing the parent and target. No claim of independence conditional on the exact sum for macroscopic patterns is made. This is an exact-fibre, growing-arity analogue of the earlier independent color-word construction. It shows that a hypothetical counterexample has very rich high-order relations even after arbitrary small membership prescriptions. It does not compress those high-order relations to equal triple sums: prescribing all but three sites is far outside r=o(sqrt(v)).

## 5. Boundary

The theorem supplies a new non-Cartesian concentration and exact-fibre law, not the missing inference from the bounded-cubic hypothesis to a contradiction. In particular the existing native-centre rectangles are neither uniformly distributed subsets of a large driver pool nor guaranteed to have bounded density relative to that slice. No claim is made that their correlated cells obey (3) without that condition. Formula (6) does not imply an h=3 collision. All analytic arguments are written; the companion exact finite regression checks triple uniqueness, subset-sum and repeat-removal identities, binomial mode and variance, and prescribed-membership fibres, not the asymptotic Fourier limits or a Lean verdict. No upstream root submission.
