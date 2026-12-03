# Periodic lifts with independent local residue restrictions

Let M≥1, let U(M) denote the group of units modulo M and let nonempty R⊂Z/M. Put S=R+R (diagonal pairs are allowed among the residues since different positive lifts can have the same residue). For u∈U(M), write h(u) for the least positive k with ku∈S, write α for the uniform mean of 1/h(u), and set δ=|R|/M. This note proves α≥δ when, under the Chinese remainder isomorphism, R is a Cartesian product over all prime-power factors. In particular it covers every R modulo every prime power. It establishes no unrestricted bound on f(n).

## Local shell lemma

Let m=p^v, v≥0, with p prime. Set Ω_t={x mod m:gcd(x,m)=p^t} for 0≤t≤v; Ω_v consists of zero. For every nonempty X⊂Z/m and every c∈Z/m there exists t with

    |(c+X+X) ∩ Ω_t| / [p^t φ(p^{v−t})] ≥ |X|/m.

For v=0 all quantities have the unique possible value 1. Suppose v≥1. Let f_i count the elements of X in class i modulo p, and I={i:f_i>0}. For 1≤l≤max f_i let I_l={i:f_i≥l}. If |I|≥2 and s belongs to c+I_l+I modulo p, the fiber above s of c+X+X has at least l points: translate an X-fiber of size ≥l by c and any one element in the other specified fiber. The Cauchy–Davenport theorem on Z/p gives |c+I_l+I|≥min(p,|I_l|+1). After deleting the residue zero this leaves at least min(p−1,|I_l|), hence at least (1−1/p)|I_l|, nonzero fibers of size ≥l. Sum over l. The number of units in c+X+X is at least (1−1/p)Σ_l |I_l|=(1−1/p)|X|. This proves the lemma with t=0.

If I={i} and c+2i is nonzero modulo p, then every member of c+X+X is a unit and at least |X| distinct sums occur. Again t=0 works. If I={i} and c+2i≡0 mod p, set X'=(X−i)/p in Z/(m/p) and c'=(c+2i)/p, choosing integer lifts to implement division. Multiplication by p maps c'+X'+X' bijectively onto c+X+X and sends Ω'_t onto Ω_{t+1}. The induction inequality at t for the smaller modulus gives the desired inequality at t+1, by dividing both sides by p. This finishes the induction.

## Product theorem

Suppose M=∏_i p_i^{v_i} and assume R=∏_i X_i under the CRT identification. Then S=∏_i (X_i+X_i). Select t_i by the preceding lemma with c=0 and set d=∏_i p_i^{t_i}. If U is uniform on U(M), dU has independent coordinates uniformly distributed on the shells Ω_{t_i}. This follows because modulo p_i^{v_i} the other factors of d are units and the units act transitively on Ω_{t_i}. Therefore

    α ≥ Pr(dU∈S)/d
      = ∏_i [ |(X_i+X_i)∩Ω_{t_i}| / (p_i^{t_i} φ(p_i^{v_i−t_i})) ]
      ≥ ∏_i |X_i|/p_i^{v_i} = δ.

The first inequality holds pointwise as 1/h(u)≥1/d for d u∈S. The same argument includes arbitrary translates c+R+R for product R, since the local lemma allows an arbitrary offset. Product residue sieves cannot give normalized coefficients that approach zero.

## Limit to a shell selection argument

For mixed moduli and correlated R, the single-divisor sufficient criterion used above is false. Let M=35, and take R to consist of CRT coordinates (0,1) and (1,0) modulo 5 and 7, equivalently residues 15 and 21. The three sums lie one each in the shells with gcd 1, 5 and 7. For c=0, the largest of |S∩Ω_d|/[d φ(M/d)] is 1/24, whereas |R|/M=2/35>1/24. There are no sums in the gcd-35 shell. This counterexample concerns single-divisor certification only. It establishes no counterexample for α itself.
