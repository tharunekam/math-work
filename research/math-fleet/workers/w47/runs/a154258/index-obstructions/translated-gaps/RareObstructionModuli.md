# An explicit upper bound for moduli that can carry a counterexample progression

For every positive integer Q, fewer than (5/10^18)·Q integers q≤Q can have even one residue and compatible input parity without a locally admissible Fibonacci shift. Here a shift x=F_s+F_t² uses s,t≥2 and at least one odd Fibonacci value, has x opposite to the input parity, and is locally admissible at r mod q if r−x is a unit modulo q. For even q the input parity is the parity of r. Both parities are allowed for odd q.

Thus fewer than one modulus in 200,000,000,000,000,000 can support any complete arithmetic progression of counterexamples. The count is uniform up to every Q, with the same exceptional moduli for all residues and both compatible parities. The earlier rigorous exclusion of complete covers using at most 35 odd primes is the finite-certificate input.

## A deterministic test for full support of all residues

Write T_p for the return period of the ordered Fibonacci pair modulo the odd prime p. Set Y=10^110 and B=6·3^35=300189270593998242. Call q good if it has at most 35 odd prime divisors at most Y and
$$
\sum_{p\mid q,\ p>Y}1/T_p\ \le\ 1/(8B^2).
$$
Take an arbitrary r and compatible input parity. For the small prime divisors use the forbidden residues r mod p. The finite exclusion at dfe281c4 and translated-gap theorem at 0b43ed07 give an admissible pair avoiding all these residues in every B-by-B index box. Thus their avoiding pairs have lower density at least 1/B² in growing square index boxes.

Fix a large p and a squared index t. In a full period of s, a prescribed F_s value occurs at most four times. Indeed Cassini gives y²−xy−x²=(−1)^s for (x,y)=(F_s,F_{s+1}); for each sign there are at most two y at a fixed x. The states of one period are distinct. Therefore this p rules out at most a 4/T_p fraction of the entire index grid in the limit, regardless of the residue or t. There are finitely many p|q. After deleting the pairs hit by all the large divisors the remaining lower density is at least 1/(2B²). For even q the residual condition at 2 already follows from the chosen parity. Every good q therefore has full support in every compatible class.

A full counterexample progression cannot have such support. If a progression has difference d, fix an input parity recurring in it and choose a locally admissible shift in its residue mod d. Dirichlet's theorem gives arbitrarily large primes in the resulting reduced class, with odd parity imposed by passing to lcm(2,d). Adding the fixed shift gives a represented member of the progression. The same implication in the existing formal development is `A154258.Criterion.unsupported_of_progression`.

## Tail bound from Fibonacci divisibility

For an integer P≥Y and t≤√P, all primes in [P,2P) with T_p=t divide the positive integer F_t. Since F_t≤2^t their number is at most t log(2)/log(P). These primes contribute at most log(2)/(P log(P)) for that fixed t to Σ1/(pT_p). Summing over small t gives at most 1/√P. For the primes of order greater than √P, each term is at most 1/P^(3/2), and the interval contains at most P integers. Dyadic summation gives
$$
\sum_{p>Y}1/(pT_p)\le \frac{2}{1-2^{-1/2}}Y^{-1/2}<7Y^{-1/2}.
$$
Averaging over 1≤q≤Q costs at most 1/p per divisibility condition. Markov's inequality bounds the proportion violating the tail test by 56B²/10^55.

## Head bound with all constants

Put t(q)=#{odd p|q : p≤Y}. Expanding 8^t(q)=∏_{odd p≤Y}(1+7·1_{p|q}) and bounding the frequency of divisibility by a squarefree d by 1/d yields, for every Q,
$$
\Pr_{q\le Q}(t(q)\ge36)\le 8^{-36}\prod_{3\le p\le Y}(1+7/p).
$$
Rosser and Schoenfeld, *Approximate formulas for some functions of prime numbers*, Theorem 5 and its corollary (3.20), bound the sum of prime reciprocals by log log Y+B₁+1/(log Y)², with B₁<0.262. Subtracting 1/2 gives an odd-prime sum strictly less than 5.30. Keep the factors from 3 through 31 exact, and bound the remaining factors by their exponentials. The elementary inequality 7(5.30−Σ_{3≤p≤31}1/p)<43 log 2 makes the head contribution less than
$$
(2^{43}/8^{36})\prod_{3\le p\le31}(1+7/p)=18225/4353403453897783115776.
$$
Adding the exact rational tail is strictly less than 5/10^18. The attached rational certificate also checks the exponential Taylor lower bounds used to bound log log Y. All constants are independent of Q, r and parity.

Sources: Rosser–Schoenfeld (1962), p. 70, formula (3.20), https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7 ; prime reciprocal constant https://mathworld.wolfram.com/MertensConstant.html . This is a bound on the occurrence of entire unsupported residue classes. It permits isolated counterexamples and leaves Sun's universal assertion open.
