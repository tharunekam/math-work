# At least 20,441 primes above 2^61 are necessary for either registered rectangle cover

Every prime p greater than 2^61 has ord_p(2) · ord_p(3) > 10,000,000. The accompanying exact gcd computation establishes this simultaneous-order bound without a prime-size ceiling. The earlier universal rectangle audit leaves at least 369517884537204205821/180778091922353605836800 of the plane after all primes through 2^61 and all allowed algebraic grids. Each larger prime contributes at most 1/10,000,001 in a single rectangle. Taking the integer ceiling therefore requires at least 20,441 distinct primes greater than 2^61 in either registered rectangle family. The unrestricted affine event for a prime can have a larger density.

Let u=ord_p(2), v=ord_p(3). A prime p>2^61 has u≥62 and v≥39. If uv≤10,000,000 the smaller of u and v is at most floor(sqrt(10,000,000)). The checker enumerates both orientations, assigning ties to u. For each possible smaller order n and its associated base a, calculate Φ_n(a) exactly by recursively dividing a^n−1 by every previous cyclotomic value at a proper divisor of n. Every prime with the indicated exact order divides Φ_n(a). Removing all prime factors at most 1,000 preserves any candidate p>2^61. If the residual M is at most 2^61 the whole row is safe immediately.

Otherwise partition the remaining candidate opposite exponents t into blocks of length 128. For each block, compute the exact gcd of M with the product of b^t−1 over that block, where b is the other base. Compute this product modulo M with consecutive modular powers. A common prime exceeding 2^61 would divide this gcd. When a block gcd exceeds the cutoff the checker examines its individual exponents. No block needed this fallback. The maximum block gcd was 67,114,196,264,090,609, below 2^61. The computation completed 6,224 eligible rows and 60,721,666 opposite-base powers after the direct small-cofactor skips.

```bash
node rectangle_order_cutoff_61.mjs
node rectangle_large_prime_count.mjs
```

Both commands require only standard Node.js and adjacent JSON inputs. The first validates the area deficit and the second validates the universal integer order-product bound and exact cardinality consequence. This is an exact computational certificate accompanied by the mathematical argument, without a full formalization of this search in Lean.
