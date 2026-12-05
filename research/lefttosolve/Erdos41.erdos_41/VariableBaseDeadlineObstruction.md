# A growing finite cubic lower bound for variable-base exponential rows

Fix h≥2, L≥1 and E≥0. Let v₁<⋯<v_k be a finite integer Bₕ row. Suppose for some real T,R>0 (T may also be arbitrary), λ>1, and nonnegative integer exponents 0=n₁<n₂<⋯<n_k with n_i≤L(i−1), one has

    |v_i−(T+R λ^(n_i))| ≤ E       (1≤i≤k).

All of T,R,λ and the exponents may change with k. Thus this includes moving starts in ordinary rounded geometric sequences and positive-density selections of their exponent positions. Write b_i=v_i−v₁, which preserves the Bₕ property. For all sufficiently large k,

    max_(1≤i≤k) b_i/i^h ≥ c_(h,L,E) (k/log k)^(h−1).

For h=3 this gives a growing quadratic-over-log-squared cubic deadline obstruction even if a different real base is selected at every height. It is stronger for this family than merely observing the exponential growth of an individual fixed-base orbit. No corresponding lower bound is claimed for unrestricted Bₕ rows.

## The slowly varying range

Write θ=log λ and g=R(λ−1). Suppose first kθ≤4h log k. Take s=min(k,1+floor(1/(Lθ))). Then s is at least c_(h,L) k/log k, and Lθ(s−1)≤1. From e^u−1≤(e−1)u for 0≤u≤1 and θ≤λ−1,

    b_s ≤ R(exp(n_s θ)−1)+2E ≤ (e−1)Lg(s−1)+2E.

There are binomial(s+h−1,h) different unordered h-term sums of the first s entries, including repetitions. Since all their centered sums are integers between zero and h b_s, this count is at most h b_s+1. Consequently g≥c_(h,L) s^(h−1) once s is sufficiently large compared with h,L,E. The first exponent gap is at least one, so b₂≥g−2E. Dividing by 2^h gives the desired lower bound.

## The rapidly growing range

Now let kθ>4h log k and put j=ceil(2E)+3. For large k we have k≥2j. Strictly increasing integer values give b_j≥j−1, hence Rλ^(n_j)≥1 because b_j≤R(λ^(n_j)−1)+2E. The final span obeys

    b_k ≥ R(λ^(n_k)−1)−2E
        ≥ Rλ^(n_j)(λ^(n_k−n_j)−1)−2E
        ≥ λ^(k−j)−1−2E.

Since k−j≥k/2, the last term exceeds k^(2h)−1−2E. The final rank alone is more than sufficient after division by k^h.

## How late a near-unit rational floor tail must start

Let λ=1+1/q with q a positive integer. Suppose the set of floor values at all exponents n≥m is B₃. Let n be the first exponent ≥m with λ^n≥q. Its next q ordinary power gaps are at least one, because (λ−1)λ^n≥1. The corresponding q+1 floors are distinct. Their diameter is at most (e−1)λ^n+1 because λ^q≤e. The distinct unordered triple count gives

    binomial(q+3,3) ≤ 3((e−1)λ^n+1)+1.

Thus λ^n≥cq³ for an absolute c>0 and large q. If n>m, minimality makes λ^n<λq≤2q, a contradiction. Therefore n=m and

    m ≥ log(cq³)/log(1+1/q) = (3+o(1)) q log q

in the sense of a lower bound. This conclusion allows early repeated floor values until monotonicity becomes strict. RationalPowerTails.md shows that the least valid m exists for all q≥2 and gives exact values for several small q.
