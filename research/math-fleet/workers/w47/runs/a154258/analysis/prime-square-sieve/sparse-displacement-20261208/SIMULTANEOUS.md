# Simultaneous sparse displacement obstruction for many H2 translates

This generalizes SPARSE-GAP.md from the single centre translate m²+2.
All claims concern absence of eligible prime residuals in a specified window,
not nonrepresentation by primes outside that window.

## Finite simultaneous lemma

Fix integers B>=4 and H>=2, and a nonempty finite set T of eligible Fibonacci
shifts h0<=H. Let S be the set of all eligible shifts h<=H+B (both parities).
Define the finite set of **signed** displacements
D_T={h-h0: h0 in T, h in S, |h-h0|<=B, h≡h0 (mod 2)}.
For each d in D_T other than 0 and 2, |d-1| is odd and >=3. Choose a
divisor q_d>1 of |d-1|. Set
P=lcm(2(B+1), all q_d), A=P-1, E=A²-2, Q=P E, b=Q-A.
Then gcd(b,Q)=1, b> B+E, P even, and
Q < P³ <= [2(B+1) product_{d != 0,2} |d-1|]³.
In particular
log Q <= 3 log(2(B+1)) + 3 |D_T| log(B+1).

For every integer m>=0 in the class b mod Q, m is odd, m≡1 (mod P),
m≡-A (mod E), and m>=b. For every d in D_T, m²-d is composite:
d=0 has proper divisor m; d=2 has proper divisor E; every other d has
proper divisor q_d, since q_d divides m²-1 and d-1.
Properness follows from m²-d>=m²-B>max(m,E,P).
The argument works for negative d without any natural-subtraction
ambiguity (m²>B).

If p+F_i+F_j²=m²+h0 for h0 in T and p is an odd prime with |p-m²|<=B,
the eligible candidate h=F_i+F_j² has h<=H+B and h≡h0 mod 2 because m,p
are odd. Hence d=h-h0 belongs to D_T, p=m²-d, a contradiction.

Each h0 becomes a genuine H2 input at a prime root m provided H<=2m
and m²+h0>450. Those conditions hold automatically for H<=B and B
sufficiently large. This proves simultaneous exclusion for every selected
target offset at every prime root of the reduced class.

## Quantitative unbounded consequences

Let H=B and T be the complete set of eligible shifts h0<=B.
Using F_(i+2)>=2F_i for i>=2 as in SPARSE-GAP.md, the number of all shifts
<=X is O((log X)^2). Thus |D_T|<=|T||S|=O((log B)^4) and
log Q=O((log B)^5). Linnik's least-prime theorem (citation in SPARSE-GAP.md)
produces a prime m in the reduced class with m<=C Q^L for absolute C,L.
Since m>=b→infinity, there is a universal c>0 and an unbounded sequence
of odd prime roots m such that for EVERY eligible h0<=R(m), where
R(m)=exp(c (log m)^(1/5)), the H2 input m²+h0 admits no eligible odd prime
summand within R(m) of the square. Indeed R(m)<=B for the sequence
just constructed, by the bound on log m. This is one common radius
and one common root for all such offsets, rather than a separate prime
root for each input.

There are Omega((log R)^2) distinct even eligible shifts <=R.
For a direct proof, take J=floor(log_2(R)/8), J>=6, indices
2<=i<=J and J<=j<=2J, with neither i nor j divisible by 3.
The Fibonacci parity recurrence shows both F_i and F_j are odd.
The upper bound F_k<=2^(k-1) gives
F_i+F_j²<=2^J+2^(4J)<=R for sufficiently large R.
Within a fixed j the ordinary Fibonacci values are distinct. Different
j rows are disjoint because F_(j+1)²-F_j² =
F_(j-1)(F_(j+1)+F_j)>F_J for j>=J>=6. There are Omega(J) choices
of each index, proving the assertion without a statistical assumption.
The simultaneous obstruction therefore affects at least
Omega((log m)^(2/5)) distinct eligible H2 inputs at those same roots.

The same argument with a fixed number k of selected offsets <=B yields
log Q=O_k((log B)^3); hence the stronger radius
exp(c_k (log m)^(1/3)) is simultaneous for any fixed finite list.
More generally a selection of at most O((log B)^a) offsets <=B,
0<=a<=2, gives log Q=O((log B)^(3+a)) and radius exponent 1/(3+a).
This last statement refers to the selected offsets at that B, not
to every offset up to the resulting radius unless the complete set
was selected.

No analytic primality of the original residual is assumed. The progression
construction is elementary; the passage to bounded-size prime roots
uses the published Linnik theorem. Neither has a new formal kernel verdict.
The A154258 root and both registered infinite H1/H2 obligations remain open.
