# Arbitrarily distant strict local maxima from the scalar centre

Let n>2. In G=SL₂(ℤ/n) use precisely the registered symmetric generators S,S⁻¹,T,T⁻¹. Suppose u²=1 modulo n and u differs from both 1 and −1. Write z=uI. The same conclusions about neighbours hold for its image in Q=G/{±I}.

## Every neighbour is one step closer

Let L be the minimum spelling length of z in the chosen group. A shortest spelling contains a rotation and a translation. Otherwise its value would be a pure power of T or S. The diagonal entries of Tᵏ are 1, and the powers of S are ±I and ±S. Neither can represent the specified mixed scalar, even after passage to Q. Existence of a word for these finite modular matrices follows from elementary generation of SL₂(ℤ/n); alternatively it follows by lifting a representative in SL₂(ℤ), as in the argument below.

Every cyclic permutation of a spelling for a central element has the same value. For a split with products A,B, the rotated product BA is A⁻¹(AB)A=z. In particular the spelling can be rotated to end with any specified occurrence of a letter. Deleting this occurrence of a gives a word of length L−1 for za⁻¹. The reverse word with inverse letters also spells z, because z⁻¹=z. It supplies the opposite sign for each generator type present. Therefore each adjacent element zg for g∈{S,S⁻¹,T,T⁻¹} has a spelling of length L−1. Appending g⁻¹ gives the reverse bound. Thus every neighbour has length exactly L−1. The same proof works in Q, including the case in which the two rotation signs coincide.

This argument gives a negative contribution to the translation extremum count at the height of each such scalar. Its translation neighbours have height L−1 for odd as well as even n, so the scalar is a singleton maximum plateau. It also shows that a path from z to a vertex strictly farther from the identity must have at least three steps.

## An infinite quantitative family

Take n=3m with m>1, m≡1 modulo 9. Choose u≡1 modulo m and u≡−1 modulo 3. These two congruences select a mixed scalar by the Chinese remainder theorem. For every determinant-one integral matrix C representing z, write C=I+mA and also C=−I+3B. Expanding the two determinants gives

    tr C ≡ 2 (mod m²),      tr C ≡ −2 (mod 9).

Consequently tr C=2+km² with k≡−4 (mod 9), and |tr C|≥4m²−2. Replacing C by −C leaves the absolute bound unchanged for the projective image.

Let α=((3+√13)/2)^(1/4). The cyclic shear estimate at the W03 checkpoint bounds the spectral radius of a word of length L by α^L when both letter types are present. Briefly, rotate the word so the first translation run follows a rotation. A run of j translations paired with a following rotation has operator norm at most (j+√(j²+4))/2 ≤ α^(j+1); cancellations only improve the bound. The spectral radius is invariant under the cyclic conjugation. For the present hyperbolic C its trace magnitude is ρ+ρ⁻¹, so

    L ≥ arcosh(2m²−1)/log α = 2 arcosh(m)/log α.

The proof applies to the original and projective metrics. In particular the mixed scalars supply strict local maxima at unbounded distances. A primitive determinant-one lift can also be obtained by the usual surjectivity SL₂(ℤ)→SL₂(ℤ/n): for a scalar one can explicitly choose a first column (u,n), which is primitive since gcd(u,n)=1, complete it by Bézout, then adjust its second column by an integral multiple of the first until the upper-right entry vanishes modulo n. The lower-right entry is already u modulo n since u²=1.

For n=30 the trace bound exceeds α²⁰+α⁻²⁰: writing λ=α⁴, the two roots of X²−3X−1 give λ⁵−λ⁻⁵=393, and λ⁵+λ⁻⁵=√(393²+4)<398. Every word for z has even length by reduction modulo two. Hence L≥22, which the independent direct enumeration attains.

The shear estimate is due to the earlier W03 work. Its full proof is in [layers.md](https://github.com/tharunekam/math-work/blob/277cef904c4ba684cc930a297acf6683f4d8746f/research/math-fleet/workers/w03/runs/20261203T1025Z-mo515077/deep-theory/layers.md). These scalar results do not bound the aggregate sign of sphere differences at unrelated radii. They do not establish unimodality of the whole group.

## Direct finite checks

The independent enumerator encodes the four matrix entries directly, without a primitive-column table, and performs breadth-first search with all four right generators. It checks the group order and matches each full sphere count to the W03 source. All mixed scalars and both sets of neighbours (full and projective) were checked for 13 moduli from 8 to 84, including the even and odd examples in the infinite family. For its first three moduli the distances of the selected scalars are 22 at n=30, 26 at n=57 and 30 at n=84. The packet includes every finite result and the program used to compute it.
