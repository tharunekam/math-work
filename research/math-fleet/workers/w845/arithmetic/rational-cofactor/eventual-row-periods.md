# A lower bound on eventual periods in a rational nine-factor signing

If all nine raw sign rows of a flat product are eventually periodic, at least one of their least eventual periods is at least **63**. The nine preperiods can be arbitrarily long. This is a necessary condition for a rational-input solution of Newman's original problem.

## The linear condition

Write U(X)=1/D(X) for the ordinary generating series with D(X)=∏_{k=1}^9(1−Xᵏ), let p be its coefficient sequence modulo two, and write e_k(j) for the bit that records whether the raw sign at multiplicity j is negative. Write P for U modulo two and E_k for the binary series with coefficients e_k(j). Expanding the nine factors modulo four gives C≡U−2V, with the binary series V satisfying
```
D V = Σ_k (1+Xᵏ) E_k(Xᵏ)  over F₂.
```
If p(n)=0, flatness forces C(n)=0, so V(n)=U(n)/2 modulo two. The coefficients of U modulo four have period dividing 20160. To see this, D modulo two divides 1−X^10080: the odd orders are 1,3,5,7,9, with root multiplicities at most 21, and their odd orders divide 315. Hence X^10080=1+2R in (Z/4)[X]/D and its square is 1. The proper rational series U therefore repeats from zero. A direct recurrence check over the complete initial state is included in the verifier.

## Removing long odd factors and preperiods

Suppose row k is eventually periodic with period d_k≤62. Choose L=315·2^s divisible by 20160 and all the powers of two in k d_k. Choose an odd h such that k d_k divides hL for every k. Take n₀ a sufficiently large multiple of L, beyond every transient, including 45 preceding weighted positions. At n≥0 average (sum modulo two) the h translates V(n₀+n+iL), for 0≤i<h. Since h is odd and L is a period of U modulo four, the averaged series Y still takes the prescribed value U(n)/2 modulo two at every even-parity site.

Each k divides L. The corresponding translated tail bits sum to an ordinary periodic row with periods d_k and L/k, by translation and cyclic permutation of the h summands. Its period divides d′_k=gcd(d_k,L/k), so d′_k≤62 and the odd part of k times the odd part of d′_k divides 315. The tail can be extended periodically to all integer arguments. After applying D, the coefficients of Y at n≥45 satisfy exactly the translated forcing recurrence above. The unconstrained initial 45 positions give a polynomial of degree <45 in its numerator. Accordingly, Y is a binary sum of the following columns:

* XʲP for 0≤j<45.
* For each k, each allowed d≤62, and 0≤r<d, the coefficients of P(1+Xᵏ) X^(kr)/(1+X^(kd)).

The union permits independent bits from several periods in the same row, enlarging the possible set. This makes an impossibility check for the union sufficient.

## The finite certificate

The 626 indices in eventual-period-62-certificate.json are all even-parity sites, with largest index 2414. The prescribed right sides on them add to one modulo two. Every one of the 45 homogeneous columns and 4775 periodic columns, including period one, sums to zero. Thus no assignment satisfies the necessary condition. The independent verifier uses ordinary integer partition counts and separate residue buckets for each period; it does not use elimination. A period-one generator can be omitted from the generating matrix because it is the sum of the two residue columns for period two.

Run in this directory:
```sh
node -e 'const input=require("./eventual-period-62-certificate.json"); console.log(require("./verify-eventual-period").verify(input))'
```
The programs projected-tail.js and construct-period-certificate.js regenerate the certificate with certificate(62,2420). Neither the finite XOR obstruction nor the theorem determines existence when larger eventual periods or nonperiodic inputs are allowed.
