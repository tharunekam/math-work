# A quarter-power threshold for the short denominator cofactor

Fix a reduced rational `a/b` in (0,1) which is not the Euler ratio of a squarefree positive integer. Independently select each prime p ≤ H with probability 1/p and write c/d = φ(m)/m in lowest terms for the product of the selected primes. For d>1 put q=P⁺(d) and t=d/q. For each fixed C>0 and ε>0, uniformly for 1≤T≤H^(1/4),

    H Pr(|c/d−a/b|≤C/H, t≤T)
      ≪ H^ε (H^(−1/2)T² + H^(−1/4)T^(1/2)).

Constants may depend on a,b,C,ε. For d=1 only m=1 is possible, and this cannot enter the window for sufficiently large H. Thus the normalized short-cofactor mass vanishes with a power saving for every fixed exponent below 1/4. This is a statement about rational windows of the finite independent prefix. It leaves the unrestricted two-sided derivative question open.

## The second numerator progression

Use the exact peeling and label bounds from [the preceding paper](rational-window-exact-peeling.md). Set n=q−1, A=at, k=bc−atq, y=A+k. Nonattainment gives k≠0 and y≠0, while |k|,|y|≪t and q≫H|k|/t. Set

    h=gcd(c,n), v=n/h, j=gcd(c/h,φ(t)), D=φ(t)/j,
    Y=y/h, c₁=c/(hj), G=gcd(c₁,φ(v)).

Then h divides y, gcd(A,Y)≤ab, and Av+Y=bj c₁. The first two cancellations satisfy J₀=hj and J₁=gcd(c₁,φ(Dv))≤DG because φ(v) divides φ(Dv) and φ(Dv)/φ(v)≤D. As in the preceding paper, each normalized label weight is therefore

    ≪ H h² j G / (t² q³ log H).

This time keep the actual j fixed in the shifted totient sum. In a dyad X≤n≤2X put W=X/h. Throughout the stated range W≫H/T²≫H^(1/2), so parameters of polynomial size in H are of polynomial size in W.

## Counting the large gcd values

For G≥W/B let U=φ(v)/G≤2B, a positive integer. For every e dividing v,

    bj φ(e) divides U(Av+Y),

since φ(e) divides φ(v) and φ(v) divides U c₁. For W^(1/4)≤e≤2W^(1/2) write v=eℓ. Put M=bjφ(e), g=gcd(U,M). The congruence for ℓ has modulus M/g before canceling gcd(Ae,M/g). If solvable this last gcd divides Y and is at most gcd(Ae,Y)≤ab gcd(e,Y). Hence the number of allowable ℓ in the dyad, for fixed e,U, is at most

    1 + O(W g gcd(e,Y) log log(3W)/(j e²)).

For each e, summing g over U≤2B costs at most 2B τ(M). The tail sum of gcd(e,Y)/e² for e≥W^(1/4) is O(τ(|Y|) W^(−1/4)), by expanding over divisors of |Y|. Both divisor functions are O_ε(H^ε). Summed over the middle divisors and U, the count is ≪ H^ε B(W^(1/2)+W^(3/4)/j). The factor 1/j in the second term comes from the exact second numerator. The additive 1 per progression is retained.

If v has no such divisor, it has a prime factor p>2W^(1/2). Otherwise, either a prime belongs to the middle interval, or multiplying primes less than W^(1/4) until that threshold is reached gives a middle divisor. Now v=up with u≤W^(1/2). Since p−1 divides φ(v) and φ(v) divides U c₁, we have p−1 | U(Au+Y). Resonance Au+Y=0 is absent among actual labels by the deletion argument of the preceding paper: hu=−y/A is bounded, p≍X≫t, p does not divide c, and removing p and q from the selected product would attain a/b. For each u,U the nonzero right side thus allows O_ε(H^ε) possible p. This count fits within the first summand above.

Apply the count on dyadic G intervals, taking B comparable to W/G there. Because 1≤G≤2W, this gives

    ∑ G ≪ H^ε (W^(3/2)+W^(7/4)/j),

where the sum is over actual v for the fixed t,k,X,h,j. Each v determines q, c, d and at most one squarefree label, by Euler-ratio injectivity.

## Returning to the window

Multiply by H h²j/(t²X³). Summing j|φ(t) and h| |y| costs divisor functions absorbed in H^ε. In the first term use j≤t and h^(1/2)≪t^(1/2), and in the second use h^(1/4)≪t^(1/4). The dyadic cost is

    ≪ H^(1+ε) (t^(−1/2)X^(−3/2) + t^(−7/4)X^(−5/4)).

The dyads begin at X≫H|k|/t. The nonzero k sums converge with powers 3/2 and 5/4. Finally, summing t≤T gives H^(−1/2+ε)∑t + H^(−1/4+ε)∑t^(−1/2), as claimed. Under the previously established finite-positive-derivative transfer, each fixed positive-length rescaled interval would have t>H^θ with conditional probability tending to one for every θ<1/4.

Run `node rational-window-second-progression.js` to replay the exact integer checks. The computational receipt covers the cancellation identities and modulus counting conditions. The asymptotic count follows from the argument above.
