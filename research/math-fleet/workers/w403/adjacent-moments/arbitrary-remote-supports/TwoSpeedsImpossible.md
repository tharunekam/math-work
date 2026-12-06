# Three small velocities are necessary on any collision ray

Let the ordinary and exceptional moments have rising-factorial orders \(1\) and \(3\). If their positive marks move on a nonconstant arithmetic ray, each mark has weight \(2^e Z^s\), where \(s\ge0\) is its speed and \(Z=2^t\). Equality on infinitely many parameter values gives a polynomial identity. Write \(u\) for the least positive speed on either side.

**Theorem.** At least three distinct positive speeds on the union of the two sides lie in \([u,36u]\), independently of both cardinalities, fixed marks and offsets.

Suppose there are at most two. The [fourth coefficient theorem](FourthCoefficientObstruction.md) requires a second speed \(v\), with \(iu+lv=hu\) for integers \(i\ge0,l\ge1,h\in\{2,3,4\}\). The only reduced integer pairs \((p,q)=(u,v)/\gcd(u,v)\) are \((1,2),(1,3),(1,4),(2,3),(3,4)\). The coefficients at the physical degrees \(j\gcd(u,v)\) for \(0\le j\le36\) see no other speeds, since every omitted mark has speed \(>36u\). Retain just the two moving groups and the fixed marks and rescale their degree unit by \(\gcd(u,v)\).

Now shift the parameter by \(-\min\lfloor e/s\rfloor\) over the retained marks with \(s=p,q\) on both sides. This amounts to replacing the variable by a dyadic multiple and preserves the truncated equalities. All retained moving offsets are nonnegative, and at least one is smaller than its own speed. Fixed marks have positive exponents. Distinct marks at one speed on one side have distinct offsets. **Marks at different speeds on the same side can have the same offset after normalization.** The six masks in the test are independent. They allow every such coincidence, including overlaps with fixed masks or the other side.

For fixed mask \(C\) and speed masks \(A,D\), the moment polynomial of order \(d\) is
\[
 \sum_{i,j\ge0}e_i(A)e_j(D)(d)_{i+j}W_{d+i+j}(C) Z^{pi+qj}.
\]
Here \(e_i\) uses weights \(2^e\), and \((d)_k\) is a rising factorial. Truncate this formula at degree 36. A mark with offset at least \(H\) makes no contribution modulo \(2^H\).

Through one bit the two fixed masks are empty. The ordinary and exceptional masks have identical parity at speeds \(p,q\), giving four possible tuples. To extend precision \(e\ge1\) to \(e+1\), a new weight \(2^e Z^s\) changes the order-\(d\) moment by \(d 2^e Z^s W_{d+1}\equiv2^e Z^s\bmod 2^{e+1}\), because \(d\) is odd and \(W_{d+1}\equiv1\bmod2\). Discard a tuple if any old coefficient at degrees outside \(0,p,q\) disagrees at the new precision. Independently choose the exceptional bit in each of the three masks. The discrepancies determine the corresponding ordinary bits. Once \(e+1\ge q\), enforce the normalization above.

To double precision from \(h\) to \(2h\), write \(P,T\) for the present ordinary and exceptional polynomials and \(U,V\) for moments of orders 2 and 4 on their respective masks. Each of the six masks receives an independently chosen high word \(2^h z_i\). Products involving two new marks vanish. The coefficient system through degree 36 over \(\mathbb Z/2^h\mathbb Z\) therefore has right side \((T-P)/2^h\) and columns \(U,Z^pU,Z^qU,-3V,-3Z^pV,-3Z^qV\). The verifier constructs a combination of original rows for every rejected system and checks that its right side has strictly smaller valuation than every coefficient. For each retained system it substitutes an actual modular solution back into all 37 starting rows.

| Speeds | Tuples at 10 bits | With 20-bit extensions | Tuples tested at 14 bits | With 28-bit extensions |
|---|---:|---:|---:|---:|
| (1,2) | 19,520 | 1 | 512 | 0 |
| (1,3) | 35,392 | 0 | — | — |
| (1,4) | 166,016 | 8 | 32,768 | 0 |
| (2,3) | 36,992 | 0 | — | — |
| (3,4) | 200,832 | 8 | 32,768 | 0 |

Column four contains all elementary 14-bit extensions of the surviving 10-bit tuples. Any putative identity must pass both precision tests, so the empty frontiers prove the theorem.

This restricts [one-dimensional families](RankOneCap.md) in @kamijyojapan's registered adjacent-support theorem. Isolated numerical cases and higher-speed families remain open. Earlier moment and triple contributions are due to @RoaringRagnar, @YizhiJiao and @jknollm.

[Certificate verifier](verify-two-speeds.cjs) · [Full counts and survivors](two-speeds-check.json)
