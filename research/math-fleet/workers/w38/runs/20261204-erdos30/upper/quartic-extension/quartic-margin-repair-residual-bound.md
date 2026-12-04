# The quartic margin repair has a bounded residual operator cost

Status: complete ordinary argument, not Lean checked. This controls the allowed-support right inverse from nonnegative-quartic-extension.md on the pair subspace with zero color-specific vertex degrees. It does not prove PSD of the full completed moment matrix.

## Statement

Let n=2N, N>=363, with equal site color classes A,B. Let H be the space of unordered-pair coefficient vectors f such that, for every site i and either color C,

sum_(j in C, j!=i) f_ij=0.

For a four-set vector h, let G(h) be the symmetric matrix on unordered pairs: its entry at disjoint pairs e,g is h_(e union g), and its diagonal and intersecting-pair entries are zero.

Let R_good be the allowed-support, color-compatible4→3 margin inverse constructed in nonnegative-quartic-extension.md. For every compatible margin vector b vanishing on AP-triple rows,

|f^T G(R_good b) f| <=4096 ||b||_infinity ||f||_2^2,  f in H.

The constant is independent of n. Applied to the actual discrepancy ||b||<=180p^4, the residual quadratic error is at most737280p^4||f||^2.

## 1. Exact coface contraction for a pair square

Define, on each four-set Q,

c_Q=2 sum_(three pairings {e,g} of Q) f_e f_g.

Then f^T G(h)f=sum_Q c_Q h_Q. For a triple T and completion color C,

(Lc)_(T,C)
 =-2 sum_(e={a,b} subset T, remaining site z)
       f_ab sum_(v in T outside{z}, color(v)=C) f_zv.

To prove this, first sum over the fourth site x outside T. Each pairing contributes f_ab sum_x f_zx. The full sum over x of color C, x!=z, is zero by the definition of H; the omitted sites are exactly the displayed vertices of T.

Taking absolute values over both colors and all triples gives

||Lc||_1 <=4 sum_T(
 |f_ab f_ac|+|f_ab f_bc|+|f_ac f_bc|)
 <=4(n-2)||f||^2.

For the last inequality, the graph connecting pair vertices sharing one endpoint has degree2(n-2), and |uv|<=(u^2+v^2)/2. Write D=4n||f||^2 for a convenient upper bound.

Further contractions of c to a smaller face can be bounded using this first contraction and fixed face multiplicities. No extra factor of n is introduced in their l1 norms.

## 2. Pure-color components

For AAAA, f restricts to a vertex-balanced pair vector on N sites. Use the R4 formula from the previous note, and let M=||b||_infinity.

Its lower contractions satisfy |s_e|<=NM, |t_i|<=N^2M/2, |S|<=N^3M/6. If D_A=4N||f_AA||^2, the l1 norms of the triple, pair, vertex, and empty-face contractions of c are at most

D_A, (3/2)D_A, D_A, D_A/4.

For example each four-set containing a fixed pair contributes twice when the triple contraction is summed over triples containing that pair. Summing absolute values over all pairs then introduces a factor3/2.

Using N-j>=N/2 for j<=6 gives, term by term in R4, bounds

8M,24M,32M,16M

times ||f_AA||^2. Thus80M, and in particular128M, suffices. BBBB is identical. For a deliberately loose total bound below, allow128M||f||^2 for each component.

## 3. AAAB and ABBB components

For AAAB, use the notation beta,delta,s,S of the explicit inverse:

h_(abc,z)
 =beta_abc/N
  +sum_(ab subset{a,b,c})delta_(ab,z)/(N-4)
  -sum_(a in{a,b,c})s_(a,z)/[(N-4)(N-3)]
  +2S_z/[(N-4)(N-3)(N-2)].

Here ||beta||<=M, ||delta||<=2M, ||s||<=2NM, and ||S||<=N^2M.

The needed l1 contraction bounds of c are:

- for AAA triples completed by B: at most D;
- for AAB triples completed by A: at most D;
- for a fixed cross-color pair(a,z), summed over its other two A sites: at most D in total over(a,z);
- for a fixed B site z, summed over the three A sites: at most D/3 in total over z.

The last two follow respectively from each four-set being counted twice in its AAB faces containing the fixed cross-color pair, and three times in all its AAB faces with that B site.

The four inverse terms therefore contribute at most

8M,32M,64M,(128/3)M

times ||f||^2. Their total is below160M. ABBB is symmetric.

## 4. AABB component

Write P,Q,T=D_A P=Q D_B^T as in the inverse

h=R_A Q+P R_B^T-R_A T R_B^T.

For the first term, R_A Q, the triple lift has coefficient at most2/N and the lower B-pair contraction has coefficient at most4/N^2 with magnitude at most NM. Their respective dual l1 bounds are D and D/2, giving16M+16M=32M times||f||^2. The term P R_B^T gives the same bound.

For the double inverse, expand it as

sum_(u in{a,b},v in{z,w})T_uv/(N-2)^2

 -sum_(u in{a,b})rowSum(T)_u/[(N-1)(N-2)^2]

 -sum_(v in{z,w})colSum(T)_v/[(N-1)(N-2)^2]

 +total(T)/[(N-1)^2(N-2)^2].

The magnitudes of T, its row/column sums, and its total are at most NM,N^2M,N^3M. The corresponding dual l1 bounds are2D,D,D,D/2. For instance a cross-color pair contraction is obtained by summing an AAB triple contraction over its extra A site; summing over the two A sites of each such triple gives the factor2.

Each of the four terms is at most64M||f||^2. Thus the double inverse costs at most256M, and all of AABB at most320M.

Adding all five composition components gives

|f^T G(Rb)f| <=(128+128+160+160+320)M||f||^2
             <=1024M||f||^2.

## 5. Restricting to allowed supports

The graph of disjoint pair vertices whose union is forbidden has maximum degree at most7n.

For a fixed pair e, an AP triple containing both its endpoints has at most three choices for its third site, followed by at most n choices for the fourth. An AP triple containing just one endpoint of e has at most n-1 choices per endpoint: a fixed site lies in at most n-1 AP triples. Thus AP-containing unions contribute at most5n neighbors. Equal-difference or equal-sum parallelogram neighbors contribute at most2n more.

Since ||Rb||<=15M/(N-3), deleting its forbidden entries changes the operator norm by at most

7n*15M/(N-3) =210N M/(N-3) <=280M.

Let z=(I-T_bad)^(-1)b. For N>=363, ||z||<=2||b|| because||T_bad||<=180/(N-3)<=1/2. Then R_good b=P_good Rz, so its residual quadratic norm is at most

(1024+280)*2||b||=2608||b||<4096||b||.

This proves the stated bound.

## Boundary

The estimate concerns only the extra fourth moments used to enforce exact margins after forbidden entries are masked. It exploits the exact color-incidence kernels and therefore does not follow from a naive entrywise or full-row norm estimate.

The genuine fourth-moment baseline, the deletion of its arithmetic collision entries, and the change of the cubic cross block in the Schur complement still require a full positivity analysis. This bound closes none of those obligations by itself.
