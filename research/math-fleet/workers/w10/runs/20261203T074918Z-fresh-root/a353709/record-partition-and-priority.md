# Three predecessors at a new power of two

**Handwritten research.** These statements have no Lean compilation receipt. The checked PrefixCover.lean and its four declarations are unchanged. Write a(t) for the registered A353709 sequence. An earlier result of Air-crypto, which is also present in the checked source, gives prefix closure under binary submasks. Every proper submask of a chosen term has occurred strictly earlier. The greedy rule also makes the binary supports of any three consecutive terms pairwise disjoint. [Credited source](https://github.com/lefttosolve2/open-math-agents/pull/168358)

## An unused competitor three places later

Let b be any power of two outside the supports of a(t), a(t+1), and a(t+2). Then

    a(t+3) ≤ a(t) + b.

Indeed, x = a(t)+b strictly contains a(t) as a binary submask. An occurrence of x before t would force a still earlier occurrence of a(t), contradicting injectivity. It differs from a(t). Both intervening terms lack bit b, so neither is x. The supports of a(t) and b both avoid the two intervening terms. Thus x is an unused admissible candidate when a(t+3) is selected. This proof also covers t=0.

## Partition at a dyadic record

Suppose t≥3, H=a(t)=2^B, and all earlier values are below H. Then the supports of the **three immediately preceding terms** form a disjoint partition of the B low bit positions. In particular,

    a(t−3) + a(t−2) + a(t−1) = H−1.

The three supports are disjoint and lie below bit B. If any lower bit b were absent from their union, the preceding inequality would give H≤a(t−3)+b. This is impossible because adding an absent bit below B to a(t−3)<H still gives a number below H. The condition on earlier values holds at the first crossing of each dyadic threshold. The crossing value itself is H because the first term using a new high bit must have every proper submask already present.

Every later term y<H consequently meets at least two blocks of that particular partition. If it met at most one, it would be a submask of one predecessor, or zero, so it would already have occurred by time t−1.

For t>3 the term immediately following a dyadic record is always below H. If it exceeded H, overlap with the preceding H rules out (H,2H). The first crossing rule would force a(t+1)=2H. The partition at t+1 would then require a(t−2)+a(t−1)=H−1. Comparing with the partition at t would give a(t−3)=0, impossible since t−3>0. Injectivity excludes equality with H. Consequently a(t+1) meets **both** a(t−3) and a(t−2), since it is disjoint from a(t−1).

## Comparisons between different outside rows at a hypothetical three-vertex component

Assume a permanently missing pair graph component is a path with center bit A and leaf bits B<C, where a bit denotes its power-of-two value. Use the previously established handwritten projected tail grammar. A short gap between centers has singleton leaves in one order. A long gap reads A, blank, BC, blank, A. A blank is a term x with none of the three bits. The outside base of a term erases these three bits.

At every sufficiently late blank time t, the term at t+3 has a nonempty projection S. For the first blank of a long gap that projection is A. For its second blank it is a singleton leaf when the next gap is short and BC when the next gap is long. Every s in S is absent from the blank and from both intervening terms by spacing. The first inequality therefore gives

    a(t+3) ≤ a(t) + min(S).

In every long gap the outside base of its final center is at most the outside base x of its first blank. At two successive long gaps let x be the second blank of the first gap and y the outside base of the following BC term. Then y+B+C≤x+B, hence y+C≤x. These inequalities compare the actual competing outside rows. They do not produce a closed chain of strict decreases. For an isolated missing edge the same three-place competitor inequality applies whenever the later tag is absent at the original position, but some blanks can be three positions apart. Neither an isolated missing edge nor a three-vertex component has been excluded. Surjectivity remains unresolved.

The saved OEIS table has 16,385 terms. Reading those existing values checked the local bound at all 16,382 complete windows and the partition at all 17 relevant dyadic records. This finite check is supplementary. The above arguments stand separately, and no priority or novelty claim is made beyond the reviewed local notes and the three OEIS entries. [Finite check](record-partition-finite-check.json) · [A353709](https://oeis.org/A353709) · [Index of each power](https://oeis.org/A353405) · [Running records](https://oeis.org/A353720)
