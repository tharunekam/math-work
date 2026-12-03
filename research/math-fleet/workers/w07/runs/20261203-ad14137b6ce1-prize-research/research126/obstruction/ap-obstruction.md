# Uniform prime-support bound for arithmetic progressions

This is an independently derived obstruction for one class of sets. It carries no novelty claim and does not settle the open little-o statement.

Let A = {a+ih : 0 ≤ i < n}, with integer n ≥ 2, a ≥ 0 and h ≥ 1. Write L = 2n−3. The restricted sums include precisely 2a+kh for 1 ≤ k ≤ L. Indeed 1 ≤ k ≤ n−1 is realized with i=0,j=k, and n ≤ k ≤ 2n−3 with i=k−(n−1),j=n−1. Put g = gcd(2a+h,h), u = (2a+h)/g and d = h/g. Then u,d are positive, gcd(u,d)=1 and the L normalized sums are U_j=u+jd, 0 ≤ j < L. Define r as the number of different primes dividing at least one U_j. The supporting-prime count of the original restricted pair sums is ≥ r.

Every prime p ≤ L with p ∤ d divides at least one U_j since the first p terms run through every residue class modulo p. Consequently

    r ≥ π(L) − ω(d) ≥ π(L) − (log d)/(log 2).

For each supporting prime p, choose j_p with maximal v_p(U_j). Delete the union D of the selected indices. Then |D|≤r. For j≠j_p, p^v_p(U_j) divides both U_j and U_{j_p}, hence (j−j_p)d. Since p∤d, v_p(U_j) ≤ v_p(|j−j_p|). Therefore

    v_p(∏_{j∉D} U_j) ≤ v_p(j_p! (L−1−j_p)!) ≤ v_p((L−1)!).

The latter division follows from the binomial coefficient. For primes not supporting any U_j the valuation on the left is zero. This proves that the entire residual product divides (L−1)!. At least L−1−r of the retained indices are nonzero and each U_j at nonzero j is ≥d. If d>1 then

    r ≥ L−1−(log((L−1)!))/(log d).

This holds even if L−1−r < 0. For d=1 the first inequality gives r≥π(L) directly. For d≥2 and log d≤√L, the first inequality gives r≥π(L)−√L/log 2. For log d>√L, the second gives r≥L−1−√L log L. Thus uniformly in a,h, r≥(1−o(1))π(L) as L→∞ by the prime number theorem. The choice a=0,h=1 attains exactly π(2n−3) for n≥2. In particular, taking the minimum among arithmetic progressions gives an asymptotic equivalent to 2n/log n. The same lower bound applies whenever the restricted sumset of an arbitrary A contains any progression of L positive terms: use its first term and common difference in place of 2a+h and h in the normalization above.

# Separate height obstruction

Graham's GCD theorem (R. Balasubramanian and K. Soundararajan, *On a conjecture of R. L. Graham*, Acta Arith. 75 (1996), 1–38, https://matwbn.icm.edu.pl/ksiazki/aa/aa75/aa7511.pdf) says that a set of n≥2 distinct positive integers contains a pair a,b with a/gcd(a,b)≥n. The pair must have distinct elements. It follows that (a+b)/gcd(a,b)≥n+1. This rules out a common proposed sufficient condition for constructing a small supporting-prime set, namely that every gcd-reduced sum should be bounded in size by o(n). It says nothing about the prime factorization of the large reduced sum.
