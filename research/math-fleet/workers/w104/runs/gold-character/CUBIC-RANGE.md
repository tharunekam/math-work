# Entire cubic-twist families for Gold indices through twelve

For every even degree $n\ge12$, every $s\in\{2,4,6,8,10,12\}$ with $\gcd(s,n)=2$, and either $t=1,2$, put
$$
d=2^s+1+t(2^n-1)/3.
$$
If $d$ is a unit modulo $2^n-1$, it has a derivative fiber containing at least six inputs. The same conclusion holds for its reciprocal exponent and Frobenius orbit.

If $4\mid n$, the condition on the gcd forces $s\equiv2\pmod4$. Then five divides both $2^s+1$ and $(2^n-1)/3$, so there are no unit candidates. For $n\equiv2\pmod4$ the [cubic character theorem](GOLD-CHARACTER.md) applies above its explicit quadratic threshold. The finite code enumerates every degree at which that inequality can still fail, every allowed index and both choices of character. The polynomial $y^2-Gy+1-81(2D+5)$ has one positive root, so the first strictly positive value ends the enumeration for each fixed $s$. The 49 residual unit cases span degrees 14 through 62. Each has six explicit integers and a common derivative output in the listed irreducible binary field. The independent Python verifier certifies irreducibility and recomputes the twelve full powers for each record.

[All 49 certificates](cubic-six.jsonl) · [Independent verifier](range.py) · [Deterministic search](search_range.cpp) · [Input builder](build-input.py) · [Replay](cubic-range-replay.txt)
