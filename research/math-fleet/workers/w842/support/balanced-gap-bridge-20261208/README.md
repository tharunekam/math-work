# Balanced supports for residual gaps in the Erickson divisor sieve

For every integer `m ≥ 490000` and every `c > m`, an exact `c`-edge-coloring of the countably infinite complete graph can avoid all infinite induced cliques with exactly `m` colors. The new interval is `490000 ≤ m < 800000`. The 32 native runs cover 1,580 target intervals and 3,066,020,506 explicit CRT residual checks. Balanced supports and individual witnesses close all 11,932,984 target–gap pairs left by the interval sieve. [Complete run receipts](coverage.json)

This computation extends the [previous all-total range](../independent-gap-sieve-20261208/MORE.md). It reuses the [W842 affine-plane construction](../independent-gap-sieve-20261208/README.md), the [balanced four-role argument](https://github.com/tharunekam/math-work/blob/796ca55cc19016987a9b75f19d710736cda70b9f/research/math-fleet/workers/w842/support/balanced-low-targets/README.md), and the earlier work of Stacey and Weidl, Ranđelović, @ordinarybob, @Air-crypto, @i-qedaudit and the W842 contributors. The range is a finite computational theorem about the catalog statement. A complete Lean proof of the registered far branch remains open.

## Exhaustive division of the pairs

For targets in an inclusive interval `[s,e]`, the near-ratio, far-ratio and different-residue results leave gaps `g = c-m` divisible by three in `(99s,511e]`. The C++ program checks the prime-field divisor witnesses by the two-prime CRT and 64-bit-mask argument used in the previous packet. It emits every gap that has no uniform field witness, then writes the completed row. The Python program checks the order, endpoints and completeness of the rows. It discards individual pairs only when they satisfy one of the cited near or far bounds. Within a retained gap, it separately checks the even and odd targets.

## One balanced witness for several targets

Take a fixed gap and targets `l,l+2,…,u`. Choose an order `n`, attachment shift `h`, support threshold `S` and tuple size `r`. For every target `m` in the progression, `T(S−2)<m−h<T(S)`, where `T(k)=k(k−1)/2`. Either `T(S−1)<l−h` or its difference from `l−h` is odd. Also `T(S)−2(r−1)>u−h`. Each possible smaller attachment shift is checked for triangular exceptions throughout the progression. Under these conditions, the balanced construction avoids every target when it uses the appropriate number of supports. That number is `(T(n)+h−m−g)/2`. Its maximum occurs at `m=l`, its minimum at `m=u`, and each is an integer because the targets differ by two. Thus one lower bound on the surviving supports certifies the whole progression.

The four roles contain `q=floor(n/4)` labels each with `f` copies of each label. Write `M=fq`. The [earlier proof](https://github.com/tharunekam/math-work/blob/796ca55cc19016987a9b75f19d710736cda70b9f/research/math-fleet/workers/w842/support/balanced-low-targets/README.md) gives the conflict expectation and the first integer upper bound for dense tuples. If a progression has no witness, the program bisects it. Singletons may also use the cited triangular families, a fresh affine-plane witness, or the four-role random-color inequality from the previous packet.

## Weighted dense-tuple bound

For a fixed set of `r` positions, the selected slots in each role form a uniform unordered `r`-subset. Let `0<y=u/v≤1` and `F(X)=(1+y((1+X)^f−1))^q`. The coefficient of `X^r` counts slot subsets with weight `y` per occupied label. A four-role choice with total occupancy at most `S` has weight at least `y^S`. After summing over the position sets, the expected number of dense tuples is therefore at most `y^(−S) ([X^r]F(X))^4 / binom(M,r)^3`. This is the equal-multiplicity case of the [earlier weighted sampling calculation](https://github.com/tharunekam/math-work/blob/b53a3983bf8eca883b5639507a13f400762225f9/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/balanced-slots-512.md).

Put `A_j=j! v^j [X^j]F(X)`. Differentiating the expression for `F` gives `A_0=1` and

$$
A_j=\sum_{k=1}^{\min(f,j)} ((q+1)k-j)\binom fk u v^{k-1}\frac{(j-1)!}{(j-k)!} A_{j-k}.
$$

The dense bound is `A_r^4 / (u^S v^(4r−S) (r!)^4 binom(M,r)^3)` whenever `4r≥S`. All accepted capacities use integer numerators and denominators. Floating-point expressions only select rational weights or skip candidates. With `p=(f−1)/(M−1)`, the expected number of conflicting pairs is `binom(M,2)(2p−p²)^2`. Deleting at most the floor of the sum of the two expectations leaves the certified capacity in some sample. An independent comparison against direct rational polynomial multiplication agreed on 711 small inputs.

A final check gives six copies to each of `q-60` labels and seven copies to the other 60. The weighted polynomial is then `F(X)=P(X)^(q-60) Q(X)^60`, with `P(X)=1+y((1+X)^6−1)` and `Q(X)=1+y((1+X)^7−1)`. The verifier uses the [original 512m weight](https://github.com/tharunekam/math-work/blob/b53a3983bf8eca883b5639507a13f400762225f9/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/balanced-slots-512.md). Write `A=P(vX)`, `B=Q(vX)`, `D=AB`, and `N=(q−60)A′B+60AB′`. For `H=F(vX)`, the identity `DH′=NH` gives the integral coefficients recursively. The dense bound uses `([X^r]H)^4/(u^S v^(4r−S) binom(M,r)^3)`. The pair agreement probability is `((q−60)6·5+60·7·6)/(M(M−1))`, where `M=6q+60`. Direct multiplication of rational polynomials and direct counting of agreeing slot pairs matched the generalized recurrence and conflict expectation on 560 small inputs.

## Reproduction

Build with `g++ -std=c++17 -O3 -Wall -Wextra -Werror scan.cpp -o scan`. For each triple `upper lower width` in the receipt, run `./scan upper lower width > rows.csv`, then `python3 -I balance.py rows.csv upper lower width`. The scan and bridge must each exit zero. The bridge prints the raw scan SHA-256 and all counts. Each interval begins immediately below the preceding one.
