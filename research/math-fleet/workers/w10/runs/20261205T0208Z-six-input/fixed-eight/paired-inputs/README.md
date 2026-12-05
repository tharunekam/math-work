# Fixed-eight paired input check

For the two fixed-eight Pell branches in the parent folder let F(x)=(1+x)(1+8x)(1+cx), where c=2t²−1. The original four marks are 1,r,z,s with r+s=6z+9, rs=z²−1, c=8z+9. Source: https://mathoverflow.net/questions/511399 .

## Input-first factor test and complete obstruction

To find two more inputs x and 8x, suppose K²=8(x+1)(64x+1), and reduce p/q=K/(x+1). If positive integer ordinates Y,Z exist at x,8x, eliminating c gives

    (pY−qZ)(pY+qZ)=7q²(64x+1)(8x+1)>0.

Enumerating all positive factor pairs recovers every possible Y,Z and c. The code tests c, the Pell parametrization and distinctness of the six original inputs. The first large prime-modulus-admissible x=6135882641 gives p/q=417770/18463, 486 factor pairs, six integral ordinate pairs and zero integral c. Five explicit samples across the two relevant norm-3969 orbits are in ratio-eight.json. Every prime factor used is in SymPy's deterministic primality range below 2^64.

There is in fact a uniform obstruction. A prime p other than 7 dividing 8x+1 to odd order divides neither x+1 nor 64x+1. Simultaneous squarehood therefore forces p to divide both cx+1 and 8cx+1, hence 7. The squarefree part of 8x+1 must be 1 or 7. Reduction modulo 8 excludes 7. So 8x+1 must be square. But K²≡2(x+1)² modulo 3 forces x≡−1 modulo 3 and consequently 8x+1≡2 modulo 3. Thus the entire leading-squareclass x,8x family is impossible at any positive integral c. Dropping the K condition gives a different problem.

The adjacent affine choice x=7u−1, y=8u−1 makes y(1+y)(1+8y)/[x(1+x)(1+8x)] square precisely when K²=8(64u−7)(7u−1). The norm equation U²−14V²=225 then has U=128x+15 and V=4K. Inverse multiplication by 15+4√14 reduces positive V until V<60. Exhausting 0≤V<60 leaves (U,V)=(15,0),(27,6),(69,18). In the first orbit U≡1 modulo 7, while the required x≡6 modulo 7 gives U≡6 modulo 7. In the other two orbits V stays even and U stays congruent to ±5 modulo 16, while the required U is congruent to 15. This affine leading-squareclass variant has no candidate.

## Simultaneous multiples without the squareclass restriction

For a positive integer M, consider two candidate inputs Mr and Ms. The source identity for the complementary pair gives

    F(Mr)F(Ms)=B(M) B(8M) B(cM),   B(k)=(kz+3)²−(k−1)(k−8).

Call this degree-eight polynomial N(z). Its leading coefficient is (64M³)². The source computes a rational polynomial square approximation by multiplying the polynomial part of sqrt(N) by D=16M to form an integral quartic Q. It checks that R=D²N−Q² has degree at most three for every M. If R is nonzero, any positive integer z above the computed cutoff satisfies Q≥Q₄z⁴/2, |R|<Q and R≠0. The last assertion uses the Cauchy root bound on the residual polynomial. These estimates preclude a square N, because every nonzero difference between Q² and another nonnegative integer square has magnitude at least 2Q−1. The code generates every remaining z from both complete Pell orbits and checks the product identity by direct multiplication. For M=1 the identity is exact and the two marks are the existing r,s.

For 2≤M≤10000 the residual polynomial was nonzero in every case. Across the 226,400 surviving (M,branch,index) cases there was no square even for the product. These bounds cover all Pell indices for each tested M. Other pairs of new inputs, and larger variable scales, remain open.

Reproduce the packet with Python 3 and SymPy from this directory.

```sh
python -B paired.py > ratio-eight.json
python -B multiplier.py 1 10000 > multipliers-10000.json
```
