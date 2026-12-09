# Independent audit of the input denominator \(3Q\)

Let \(Q=56{,}598{,}313\). I verified the complete cyclic-denominator test for \(d=3Q\) under the assumption that \(Q\) is the largest prime dividing \(de\). It excludes a positive rational-square affine endpoint for every reduced numerator at that input denominator and that cap. The argument preserves the three residue classes modulo nine separately and does not use the nine's-complement proof for \(d=Q\). [Frozen proof for \(3Q\)](../affine-positive/exceptional-three-q.md)

## Coverage of the three components

The modulus of an input tail after the first decimal digit is \(D=d^2=9Q^2\), and its reduced numerator belongs to \(5(\mathbb Z/D\mathbb Z)^{\times 2}\), the set of five times squares of units. The order of ten modulo nine is one and its order modulo \(Q^2\) is \(L=Q-1\), so every such input has exact period \(L\). Every cyclic difference word has period dividing \(L\). The previously checked prime-support table, \(v_Q(e)\le1\), and \(9\nmid L\) imply \(e\mid3Q\) just as they did for \(d=Q\). Thus the output cyclic fraction must be some integer numerator divided by \(D\). A larger prime in \(e\) would fall outside this implication. [Order-table audit](affine-exceptional-q-review.md)

The unit squares modulo nine are \(1,4,7\), so their fivefold multiples are \(5,2,8\). Each is fixed by multiplication by ten. For each such residue \(s\), every large-component orbit modulo \(Q^2\) pairs with it. There are exactly \(Q\) large orbits, with unique representatives \(1+jQ,\ 0\le j<Q\), because the orders at \(Q\) and \(Q^2\) both equal \(Q-1\). Each large orbit meets the eligible square coset at half of its positions. CRT on both a residue and its square root makes its pairing with \(s\) eligible. Other positions of the orbit can also be tested as representatives because rotating a cyclic word preserves its reduced denominator. Distinct \(s,j\) yield distinct product orbits. Thus the three branches exhaust exactly \(3Q=169{,}794{,}939\) product orbits.

The implementation constructs the unique CRT lift of \(r=1+jQ\) by adding \(Q^2[4(s-r)\bmod9]\). This gives the specified small residue because \(Q^2\equiv7\bmod9\) and \(4\cdot7\equiv1\bmod9\), and preserves the large residue. The nonnegative expression used in C++ avoids unsigned underflow. The lift is in \([0,D)\).

## Prefix test and independent replay

Starting with the combined remainder divided by \(D\), the program reads 19 digits and obtains the first 18 unsigned adjacent differences. If these form the zero-padded integer \(C\), the only possible candidate is \(v=\lceil CD/10^{18}\rceil\), and it is retained precisely when \(10^{18}v<(C+1)D\). The interval contains at most one integer because \(D<10^{18}\). Its remainder for the next decimal place is \(10^{18}v-CD\). Input and candidate digits thereafter use exact long division. Both periods divide \(L\), so equality for all \(L\) digits would pass the cyclic test. The implementation stops at the first mismatch and does not infer equality from the 18-digit prefix. The exceptional all-nines expansion of one would require the entire input to alternate 0 and 9, impossible for its exact period \(L>2\). All three runs also report zero all-nines prefixes. The largest prefix products fit in 128 bits and tenfold remainders fit in 64 bits. [C++ source](../affine-positive/exceptional_three_prime.cpp)

I compiled the frozen C++ source and ran the complete inclusive range \(j=0,\ldots,56{,}598{,}312\) for each \(s\). All three workers exited zero with empty stderr. Their combined stdout, in the order shown below, matched the archived JSONL byte for byte. [Three receipts](../affine-positive/exceptional-three-q-orbits.jsonl)

| \(s\bmod9\) | Orbits | Eighteen-digit candidates | Longest match | Full-period matches |
|---:|---:|---:|---:|---:|
| 2 | 56,598,313 | 1,632,379 | 23 | 0 |
| 5 | 56,598,313 | 1,631,013 | 24 | 0 |
| 8 | 56,598,313 | 1,630,710 | 24 | 0 |
| **Total** | **169,794,939** | **4,894,102** | **24** | **0** |

I independently constructed the representative in the opposite CRT direction, \(s+9[((1+jQ)-s)9^{-1}\bmod Q^2]\). I extracted 29 input digits in a single integer division and compared their 28 differences with a direct 28-digit quotient for each candidate. Three disjoint 1,000-orbit windows per branch began at \(j=0,\ 12{,}345{,}678,\ Q-1000\). Candidate counts in these windows were respectively \(35,30,27\) for \(s=2\), \(22,22,31\) for \(s=5\), and \(26,37,36\) for \(s=8\). These counts and all nine longest-prefix lengths matched the original program. This is an ordinary computational exclusion in the stated branch. It gives no unrestricted result on A087597 and no Lean or official checker ran.

| Frozen item | SHA-256 |
|---|---|
| [\(3Q\) proof](../affine-positive/exceptional-three-q.md) | 0b7451eab0b8044c4eb5cefcd893d283c23495bce8cb33b16a36b9e619080f58 |
| [Orbit source](../affine-positive/exceptional_three_prime.cpp) | 9198af6e13305fe32323ba6c74be3780ecd6c054e9295fd3fdacbe756ccc90fa |
| [Batch receipts](../affine-positive/exceptional-three-q-orbits.jsonl) | 217dfab178cb4fcd04aeda26ff4e189b6456d68083939c276188706863ebcd36 |
| [Independent order-table review](affine-exceptional-q-review.md) | 9bf9c86e5c5e2c5ffcbad728d674e4502d7bc38f0fc9fed280524269e3fdc743 |
