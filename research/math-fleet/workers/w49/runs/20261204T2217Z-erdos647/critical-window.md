# Counting surviving endpoints at the critical exponent

Let s=log 2, a=s/(1+s), and L=log log X. Fix 0<ε≤1. There are positive constants c,η depending at most on ε such that, if J=⌊c(log X)^a⌋, then for every integer q≤X^(1−ε), q≥1, and residue b modulo q,

    #{J<n≤X : n≡b mod q and τ(n−i)≤i+2 for all 1≤i≤J}
      ≤ (X/q) exp(−η (log X)^a/L)

for all sufficiently large X. This includes q=1. The bound improves the asymptotic saving of every fixed subcritical exponent in growing-window.md. It is an ordinary mathematical result about the number passing a necessary condition. Even at q=1 its right side tends to infinity.

## Counting the small prime divisors deterministically

Take H=100, let h be the least even integer at least HJ, put z=X^(ε/(4h)), u=1/L and r=1−u. Let R(n) count primes J<p≤z, p∤q, with n≡i mod p for some 1≤i≤J. A prime p≤J divides at least ⌊J/p⌋ of the J consecutive positive integers n−J,...,n−1. These incidences are distinct from those counted by R. Because 2^ω(m)≤τ(m), every surviving n satisfies

    R(n) ≤ B := J log(J+2)/s − Σ_{p≤J} floor(J/p).

This deterministic term cancels the reciprocal-prime loss from starting the random residue tests at J. Let μ=J Σ_{J<p≤z,p∤q} 1/p. Uniformly for q≤X, the omitted primes p>J dividing q have bounded total reciprocal sum. To see this, split at Y=(log X)^2. By Mertens' reciprocal-prime estimate Σ_{p≤t}1/p=log log t+O(1), the part J<p≤Y costs at most log(log Y/log J)+O(1) ≤ log(4/a)+O(1) for all large X, since log J≥(a/2)L. Above Y there are at most log X/log 2 divisors that are prime, giving an o(1) contribution. These constants can be chosen independent of fixed c, by allowing the threshold for X to depend on c.

The floor error is at most π(J)≤J. Thus for an absolute constant C (with the fixed numerical a),

    (μ−B)/J ≥ log log z − log(J+2)/s − C
              = −(1+1/s)log c + log(ε/(4H)) − C + o(1)

where the last line is a lower bound up to the indicated constant. Indeed log log z=L−log h+log(ε/4), log h=log H+log J+o(1), and (1+1/s)a=1. Choose c sufficiently small, after fixing H and ε, that μ−B≥8J for large X. Also 0≤B≤2JL and μ≤2JL there.

## Bounding the residue tests

Use the even binomial truncation of r^R. Its terms of degree j average over j-element prime subsets. For each such subset with product D there are J^j residue tuples; adjoining n≡b mod q gives one class modulo qD for every tuple by CRT. The normalized count of each class differs from 1/D by at most q/X. As in growing-window.md, comparison with the full independent product gives

    (q/X) Σ_{1≤n≤X, n≡b mod q} r^R(n)
      ≤ exp(−uμ) + Σ_{j>h} (uμ)^j/j! + (h+1)(Jz)^h q/X.

Here uμ≤2J, h≥100J, so the series tail is at most 2^(−h) using j!≥(j/e)^j. Since h log J=o(log X), z^h=X^(ε/4), the rounding term is O(X^(−ε/2)). Multiply all three terms by r^(−B). For u≤1/2 use −log(1−u)≤u+u², yielding

    −uμ − B log r ≤ −u(μ−B)+u² B ≤ −6J/L.

Also −B log r≤3J for large X, so both the series tail and rounding term remain smaller than exp(−6J/L) after multiplication. Absorbing the sum of the three contributions proves the stated result. Extending the bound to all full endpoints with 24<n≤X adds at most J small endpoints, negligible even when q≤X^(1−ε).

The ordered-factorization argument of progression-tail.md transfers this saving to a mixed late-failure bound. For every fixed integer v≥2, fix ε=2^(−v) and the corresponding c. The number of these prefix survivors with some failed budget at T<k<n is at most C_v X exp(−η_v (log X)^a/L)/T^(v−1) uniformly in integers T≥1. The factor (1+log X)^(2^v−1) in the moment estimate is absorbed since (log X)^a/L grows faster than L. A proof of either existence or nonexistence still needs information beyond these upper bounds.
