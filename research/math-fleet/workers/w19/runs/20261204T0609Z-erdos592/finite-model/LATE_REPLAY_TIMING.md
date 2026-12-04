# When the independent late parameters become visible

This concerns the restricted terminal family
X(k)=[[4,2],[1,k+2]], Y(k)=[[2],[k+6]],
with k_AB=u, k_AC=v, k_BC=w=r+4, independently unbounded.
Its finite geometric certificate is already checked. Neither that
certificate nor this order table decides the open three-level Ramsey core.

The common marked prefix is (AT BT CT)^2 AT (BS CS)^4 BS (CT BT AT)^5.
Number its marks 1 through 31. A physical header is opened when the
owner is eligible for the indicated next mark, before supplying that
mark's leaf value; skipped plain cells are run in the same owner turn.

| Next physical mark | Pair clocks just before it (AB, AC, BC) | New leaf header | Information needed now |
|---|---|---|---|
| 1 AT | (0,0,0) | A first superblock, first block | fixed T⁴ |
| 2 BT | (1,1,0) | B first superblock, first block | fixed T²S² |
| 3 CT | (2,1,1) | C first superblock | fixed T² |
| 9 CS | (5,5,5) | C second superblock, final block | right quotas v+6 and w+6; u can still be unknown |
| 12 BS | (5,5,8) | B first superblock, second block | fixed S², AB child unmarked, BC child marked |
| 16 BS | (5,5,12) | B second superblock, first block | fixed S, AB child unmarked, BC child marked |
| 18 BT | (5,6,14) | B second superblock, final block | right AB first discloses u+6; left BC sees w+2, which must agree with C's earlier w |
| 22 AT | (8,8,17) | A first superblock, second block | fixed T² |
| 28 AT | (12,12,21) | A second superblock, first block | fixed T |
| 31 AT | (14,14,23) | A second superblock, final block | left AB/AC share u+2, v+2, which must match the already recorded u,v |

The common last-block reader formula from the **two current quotas**
n,m is: prepend c copies of S and d copies of T, then issue
S^(m−c−d−1), T, F^(n−d−1). Here (c,d)=(0,1) at A, (0,5) at B,
(4,5) at C. The program only needs n≥d+1 and m≥c+d+1; all earlier
plans are constants. The right block of every pair is opened before
the corresponding left block. This fact is stronger than retrospective
locality of a completed word: B's left BC and A's two left quotas can
be compared with past right-hand disclosures. The equality is a
constraint from the same pair's promised completed trace. Choosing
an arbitrary later Architect digit on that basis would be unjustified:
one must expose a *winning* genuine Architect child and extend its
recorded history to a successful terminal branch to infer its digit.

At the seam all clocks are odd (15,15,23). In the three final leaf
rows the remaining retained tag lists are respectively
S^v T F^u, S^r T F^u, S^r T F^v. Earlier purchased positions remain
stored in each original header but precede its current physical index.
Every later child outside each last marked block is unmarked. These
facts permit real payoff replay by sharing each fresh Builder number
while the necessary views grant the owner's turn, not by assigning
the entire future numerical trace in advance. An arbitrary winning
game has not been shown to promise this restricted family. All formal
status and scope belong in the separate checker receipts.
