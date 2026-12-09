# Global approximate phase: quadratic fine matching without exact boundary or vacancy independence

2026-12-09 UTC; w57 generation 3; run w57-erdos99-20261205. Written mathematics, not independently reviewed or Lean-verified. Extends the two immediately preceding stress matching notes by eliminating the exact occupied lattice boundary and finite missing-component assumptions entirely. The lattice triple partition from NEAR-PERFECT-TRIANGLE-PACKING.md also improves the matching count.

## 1. Finite phase-label stress and partition lemma

Let A be any finite one-separated planar set. Suppose m of its original sites have injective labels S on a single unit triangular lattice phase Lambda with displacement vectors u_x, |u_x|<=epsilon<1/2. (Injectivity follows from one-separation if labels are chosen within epsilon.) Define R=S union all its unit lattice neighbors, h=|R minus S|. For each unit lattice edge with both endpoints in S, let g_e be its original squared length minus one. Define

    G=12 m epsilon^2+12 h epsilon.

All these gaps are nonnegative. Extend u to zero on Lambda minus S. The full-lattice six-direction equilibrium and finite support imply that the sum of longitudinal strains t_e=(y-x) dot (u_y-u_x) over all unordered unit edges is zero. Edges with both labels outside S contribute zero. Each edge with exactly one label in S has |t_e|<=epsilon; it meets R minus S, and there are at most 6h such edges. Consequently

    sum_{e in S} g_e
      = sum_{e in S} (2 t_e+|u_y-u_x|^2)
      <= 12 h epsilon + 2 sum_{x in S} deg_S(x)|u_x|^2
      <= G.                                                   (1)

There is no assertion that the zero extension is a one-separated infinite packing, and no exchange of the original sites. Nonnegativity is used only on edges with both labels in S, where it follows from original separation.

Partition Lambda into pairwise disjoint unit triangles: in axial coordinates color x=(i,j) by i+2j modulo 3. For every color-zero x, take {x,x+e_0,x+e_1}, with e_0=(1,0), e_1=(0,1) in axial coordinates. Every color-one label belongs to the unique triangle anchored at x-e_0, and every color-two label belongs to the unique triangle anchored at x-e_1. All three edges are unit, and these triangles partition every lattice label. At least m/3 partition triangles touch S. An incomplete one touching S contains at least one site of R minus S, because all its vertices are mutual unit neighbors. Different incomplete triangles have disjoint missing sites, so at most h triangles are incomplete. Hence at least m/3-h partition triangles have all three labels in S.

If A is triangle-free, every full partition triangle has at least one original edge with strictly positive g_e. For any delta>0, at most G/delta full triangles can have no edge with 0<g_e<delta: each such triangle contains an edge with gap >=delta, and the edges chosen from different partition triangles are distinct. Choose a fine edge from every other full triangle. They are disjoint in the original A by label injectivity and the partition. Thus an original nonunit matching of size t exists with

    t + h + G/delta >= m/3,       0 < g_e < delta.              (2)

This improves the earlier maximal-matching bound when a small missing-neighbor count is available, and needs no graph matching theorem.

In particular if m/3>h, the arithmetic hypothesis that all label-unit original squared distances are rational with reduced denominator at most Q forces an original exact unit triangle whenever

    Q G < m/3-h.                                               (3)

Indeed a positive rational gap of denominator <=Q is at least 1/Q, so under triangle-freeness the full partition triangles contribute at least (m/3-h)/Q to (1). If G=0 and m/3>h, an original triangle follows directly, no arithmetic hypothesis required.

## 2. Genuine global optimum gives a small neighbor deficit

Now let A be an original n-site global diameter minimizer of diameter D>1, and let r=n-m count the exceptional original sites not rounded to this phase. Put kappa=pi/(2 sqrt(3)). The earlier translated triangular-lattice disk averaging argument gives n>=kappa D^2+1: for any d<D, every translated diameter-d lattice disk has at most n-1 sites, else it supplies a strict n-site competitor. Average the count and let d increase to D.

Each label of R is within 1+epsilon of some original site of A. The unit triangular lattice Voronoi cells of R have disjoint interiors, area sqrt(3)/2, and circumradius 1/sqrt(3). Their union has diameter at most D+2epsilon+2+2/sqrt(3). The planar isodiametric inequality therefore gives

    |R| <= kappa (D+2epsilon+2+2/sqrt(3))^2.

For epsilon<=1/4 the added diameter is <4. In particular for D>=16,

    h <= r + kappa (8D+16) - 1 <= r+9 kappa D.                  (4)

Only this neighbor-deficit inequality requires global optimality; it comes from a strict fixed-cardinality competitor, not from a selected optimizer. It does not require any exact lattice site, a finite missing component, a unit boundary cycle, independent vacancies, or bounds on vacancy cluster sizes.

## 3. Quadratic denominator scale and large disjoint matching

Suppose there are constants K,L>0 such that epsilon<=K/D and r<=L D, for original optimizers with arbitrarily large D. For sufficiently large D we have epsilon<=1/4 and m=n-r>=kappa D^2/2. From (1) and (4),

    G/m <= C_*/D^2,
    C_* = 12 (K^2 + 2 K (L+9 kappa)/kappa).

Set delta=12 C_*/D^2. Equation (2) gives

    t >= m/4 - h = n/4 - O(D).

Since n>=kappa D^2+1, eventually t>n/5. These disjoint ORIGINAL nonunit edges have squared lengths strictly between 1 and 1+12 C_*/D^2, so each simultaneously excludes every reduced rational denominator q<=D^2/(12 C_*). The approximate tolerance is quadratic in 1/D rather than linear, but the phase-alignment hypothesis is much stronger than the unconditional almost-unit triangle result.

Moreover, if every original label-unit squared distance has rational denominator <=D^2/(4 C_*), then GQ<=m/4, while m/3-h>m/4 eventually. Equation (3) forces an exact original unit triangle. This is a conditional exact theorem allowing O(D) exceptional sites and arbitrary vacancy configurations; it does not assert that arbitrary optimizers admit the requisite alignment or arithmetic structure.

## 4. Improved finite missing-component count

In ARBITRARY-VACANCY-STRESS-DEFECT-MATCHING.md the label graph includes the full lattice minus F, displacements supported on S, and all occupied neighbors of S correspond to original sites. Apply the same triple partition to triangles touching S. At most f partition triangles touching S meet F; every other such triple consists of three original sites. The global energy bound G from that note and one positive edge per triangle now give the sharper conclusion

    t + f + G/delta >= m/3.

This removes the factor ten from the preceding face-star cover method. The energy estimates are independent of this partition argument.

## Scope

All conclusions concern the ORIGINAL optimizer; there is no assumption that snapping preserves separation from exceptional sites, nor any move of the optimizer. The true optimality input is used in (4), not to manufacture exact unit lengths by replacing A. The missing hypotheses are a common unit triangular lattice phase with uniform positional error O(1/D) on all but O(D) original sites, or an alternative structural argument yielding comparable stress and neighbor budgets, plus arithmetic control for the exact corollary. No unrestricted proof, independent review or Lean kernel acceptance is claimed.
