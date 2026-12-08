# Deterministic polynomial-time construction of the universal genuine completion family

The orbit argument in universal-good-indicator-orbits.md can be derandomized with exact integers, including its working logarithmic threshold. This supplies an effective construction for the actual original interval and any density before a coloring or a cube degree is selected.

Assume p≥16, let k=floor(log₂p), and let q=|O|≥p/2. For one of the two target weights t, every cyclic shift u and every ordinary AP Q gives a fixed subset Y of O, |Y|=b, and h=|Q|. The event to avoid for a t-set T is the INTEGER inequality
```
(q |T∩Y| − t b)² > 2 k h q².
```
The complement implies the preceding variance bound because 2k≤3 log p: log 2≥2/3 by Jensen for 1/x on [1,2]. Under uniform t-subset sampling each event has probability ≤2 exp(−4k) by the hypergeometric Hoeffding bound, since b≤h. There are fewer than p⁴ possible rotated input tests. The expected number of violations is <32(16/exp(4))^k <32/3^k<1, using exp(4)>48 and k≥4. This estimate remains valid after removing duplicate or impossible tests. For 3≤p<16 a direct finite enumeration or the original probabilistic real-threshold version suffices.

Fix a deterministic order on the q original exterior positions. After assigning a prefix, let n be the number of undecided sites, R the remaining number of points required, and for each forbidden test let c be the number of occupied assigned sites in Y and b' its number of undecided sites. The exact number of still-possible completions that violate that test is
```
∑_{j=max(0,R−(n−b'))}^{min(R,b')} 1_{(q(c+j)−tb)²>2khq²}
                                    binom(b',j) binom(n−b',R−j).
```
Summing over tests gives an integer N. Initially N<binom(q,t). For each next site choose any feasible 0/1 child whose numerator is smaller than its binomial count; one exists because the two binomial counts add to the parent count and their violation numerators add to the parent numerator test-by-test. At the leaf N is a nonnegative integer smaller than one, hence zero. The algorithm returns a fixed-size original template with every cyclic translate simultaneously valid. Repeating for floor and ceil qδ gives the full reusable at-most-2q bank, with the same genuine zero cube loss and empirical AP error sqrt(2kh)+h/p≤sqrt(3h log p)+h/p. If choosing the high-cube completion for a specified input is desired, evaluate the ≤2q genuine cube averages on that input and select the largest; for fixed s this step is polynomial in p as well.

There are O(p⁴) named tests, q prefix steps and at most q+1 summands per test. Precompute binomial coefficients through q. Thus O(p⁶) exact integer arithmetic operations suffice even with repetitions and no pruning, on integers of O(p+log p) bits. Mask bookkeeping can also be bounded by a polynomial in p. This construction uses neither a random oracle nor access to the Gowers inverse theorem.
