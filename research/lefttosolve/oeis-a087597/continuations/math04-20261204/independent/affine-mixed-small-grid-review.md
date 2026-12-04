# Independent review of the four mixed prime-order grids

Assume a positive rational-square affine endpoint and assume that \(Q=56{,}598{,}313\) is the largest prime dividing \(de\). I verified that each of \(127,23,599\) divides **both** \(d,e\) or divides neither. Occurrence of 7 anywhere in \(de\) requires 127 on both sides; occurrence of 11 requires 23 on both sides; occurrence of 13 or 23 requires 599 on both sides. Thus \(d=7Q\) is excluded at this joint cap, since that input contains seven and does not contain 127. The tests leave the case of a shared supplying prime open; they neither produce an affine identity nor exclude a larger prime in the output. The original A087597 question remains open. [Frozen theorem](../affine-positive/mixed-small-grid.md)

## Arithmetic of the shift

The earlier support table lists every possible prime under this cap. For the four primes \(p=7,11,13,23\), the **only other** prime in that table whose order modulo the prime contains \(p\) is respectively \(q=127,23,599,599\). The orders modulo \(q^2\) are respectively \(5334,506,179101,179101\), each divisible by \(p\) exactly once. The initial prime-power bound gives \(v_p(d),v_p(e),v_q(d),v_q(e)\le1\) in these four rows. Indeed, each of these primes is ordinary and the largest valuation supplied by orders at different primes is at most one. Prime-power lifting at unrelated primes introduces no factors \(p\). [Support and order table](affine-exceptional-q-review.md) · [Prime-power bound](affine-prime-order-descent-review.md)

Suppose \(q\) occurs on one side only. The combined period \(L\) then has \(v_p(L)=1\). On shifting by \(H=L/p\) digits, all components other than \(p^2,q^2\) are fixed. A side without \(q\) is fixed when \(p\) is absent there; otherwise it traverses a translated regular \(p\)-grid. The shift on \(q^2\), when present, has exact order \(p\).

The additive CRT decomposition of the mixed tail has a \(q^2\)-component with unit numerator \(\alpha\), a possible \(p^2\)-component, and a stationary remainder. On \(p^2\), the shift multiplier has the form \(1+cp\), so its \(j\)-th power is \(1+jcp\bmod p^2\). The resulting linear fractional shift is \(\ell j/p\); \(\ell=0\) includes an absent component. The complete orbit therefore consists of
\[
y+\alpha g^j/q^2+\ell j/p\pmod1,\qquad 0\le j<p .
\]
If the actual multiplier at \(q^2\) is \(g^k\) instead of the generator \(g=10^{\operatorname{ord}_{q^2}(10)/p}\), then \(p\nmid k\) because both have order \(p\) in the same cyclic subgroup. Reindex \(j'=kj\bmod p\); this replaces \(\ell\) by \(k^{-1}\ell\bmod p\). The tests permit all \(\ell\) and compare unordered multisets. They therefore lose no actual case by choosing one generator. At the next ordinary digit, multiplication by ten takes \((\alpha,\ell)\) to \((10\alpha\bmod q^2,10\ell\bmod p)\). The real common shift \(y\) is allowed to vary freely at each tested position.

## What the computation eliminates

A pure input contributes the multiset of its two-digit difference blocks, each made from a three-digit input prefix. A pure output contributes its two-digit decimal prefixes. The known half-open phase enumeration for translated regular grids covers all such multisets. For a mixed side with modulus \(D=pq^2\) put \(r_j=(p\alpha g^j+\ell j q^2)\bmod D\). At width \(w\), write \(B=10^w\) and \(Br_j=u_jD+v_j\). If \(By=C+\eta\), the mixed prefix is \(C+u_j+\mathbf1_{v_j+D\eta\ge D}\bmod B\). Hence the source enumerates every fractional phase by starting at zero and at each exact wrap \((-v_j)\bmod D\). Equality in the carry test includes the new value on each left boundary.

For mixed output, the common integer translation adds \(C\bmod100\) to each two-digit label. Subtracting each observed value in turn, sorting, and taking the least tuple gives a complete invariant of translation of a nonempty finite multiset modulo 100. Equal keys imply equality after a common translation, as one can add back the two chosen anchors. For mixed input the adjacent-difference operation need not commute with translation; the code enumerates all 1,000 translations of three-digit prefixes **before** it extracts the differences.

Three necessary comparisons are thereby exhaustive: pure input against mixed output, mixed input against pure output, and mixed input against a fixed output block. In the last comparison all mixed-derived two-digit blocks would have to coincide. A fixed input against a mixed output is impossible without a finite test: equality of the entire input tail after \(H\) forces equality of its entire aligned difference word after \(H\), but the reduced \(q^2\)-component of the mixed output has order \(p\) under this shift. A mixed or pure active tail is nonterminating; constant zero or nine words on a fixed side remain included.

## Independent exhaustive phase calculation

I independently selected representatives without marking all \(p q(q-1)\) parameter pairs. In each row the order of ten modulo \(q^2\) is \(q\) times its order modulo \(q\), so the kernel of reduction on units is contained in the rotation subgroup. Representatives of the large-coordinate orbits can therefore be chosen modulo \(q\). On returning to a fixed large representative, \(\ell\) is multiplied by \(10^{\operatorname{ord}_{q^2}(10)}\bmod p\). Enumerating just its orbits gives the independent representative counts below. They agree with the source's exhaustive walk over all parameters.

For each representative I formed **all actual breakpoints of the common translation**, without canonicalizing translations or using the source's two-stage phase enumeration. In units of \(1/(BD)\) the breakpoints are
\[
z=(iD-Br_j)\bmod BD,\qquad 0\le i<B,\quad 0\le j<p .
\]
I included zero, deduplicated the positions, and computed each tuple at the exact left endpoint as \(\lfloor((Br_j+z)\bmod BD)/D\rfloor\). The prefixes are constant until the next breakpoint. I compared the literal sorted values at width two, and the two adjacent differences at width three. For every ordinary parameter orbit its **first representative** was incompatible in all three comparisons, independently of the common translation. Every other point of that finite parameter orbit eventually reaches this representative through ordinary digit shifts.

| Compared \(p\) | Supplying \(q\) | Parameter pairs | Ordinary orbits | Width-two phase positions | Width-three phase positions | Compatible positions, all three comparisons |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 127 | 112,014 | 21 | 14,721 | 147,021 | 0 |
| 11 | 23 | 5,566 | 11 | 12,111 | 121,011 | 0 |
| 13 | 599 | 4,656,626 | 6 | 7,806 | 78,006 | 0 |
| 23 | 599 | 8,238,646 | 4 | 9,204 | 92,004 | 0 |

I also ran the unmodified primary program on all four \(p\)'s. Each process exited zero with empty stderr and reproduced its JSON byte for byte. The separate seven-grid check in the helper script also reproduced its receipt; it uses generator 6922 in place of the primary script's 4574 and rejects its 21 parameter orbits. These are ordinary arithmetic and finite enumeration results. No Lean or official checker ran.

| Frozen item | SHA-256 |
|---|---|
| [Mixed-grid theorem](../affine-positive/mixed-small-grid.md) | 4ae14220a30841befe1d08f6e41b5b4f0167ed1c7ab5e2b1442d0f0b6482e008 |
| [Four-grid program](../affine-positive/mixed_small_grids.py) | 640d639c255c5e2394aed2590a3633464cc4417de12004536a5033c1f952eab3 |
| [Modular block-translation helper](../affine-positive/mixed_seven_grid.py) | ecd1613dddb63f1fff7dc564172416a637456e0c7705e3b3292be03196280774 |
| [Pure grid functions](../affine-positive/prime_grid.py) | 1896b4178a4e1ca40ce921bf18a15f73fd297787049754fa9e0d808290852b20 |
| [Seven-grid receipt](../affine-positive/mixed-grid-p7.json) | f6e7558a56c337774fbb9cfd0ae6c44099e8fbc1e79027f08cc63c955894f87d |
| [Eleven-grid receipt](../affine-positive/mixed-grid-p11.json) | 8f91a6f5f56ff7bb7faa43c1d63542022b5d45533dd592de090194068bde7b0a |
| [Thirteen-grid receipt](../affine-positive/mixed-grid-p13.json) | dddff1e783d49e3f3b9d62a80197b0f1888099651a5815f61ca066da2ed6c68b |
| [Twenty-three-grid receipt](../affine-positive/mixed-grid-p23.json) | 7bc4fc9c90e9961036d73e05f105c2bdafa025b8f9400c5de56fec687fe2d3dc |
