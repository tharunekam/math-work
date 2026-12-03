# Smooth rigidity at a family of ternary cubic values

**Pointwise theorem.** Suppose that a twice differentiable Euclidean symmetric cubic field K satisfies the quartic obstruction (9.2) on a neighborhood in dimension three. Assume that, at the point under consideration, some orthonormal coordinates put its cubic polynomial in the form

    f(x,y,z)=a x³+3b xy²+3c xz²,          bc ≠ 0.

Then DK=0 at that point. The hypothesis refers only to the point value. Consequently any smooth connected-domain solution taking values in the orthogonal images of this family is locally, and hence globally, constant. This family includes the full-support xyz cubic, after a fixed rotation in the y,z plane and a rescaling.

## First prolongation

For a cubic C and candidate first derivative B, let S(C)B be the vector quartic of (9.2). Thus S is linear in its cubic argument. There are 45 coefficients and 30 entries in B. A smooth solution at a point satisfies

    S(C)B=0,
    S(C) H_x + S(B_x)B = 0       for x the three coordinate directions,

where H is the true second derivative and H_{x,y}=H_{y,x}. The array H has 60 coordinates. Let A be the 135-by-60 matrix of the first term in the prolonged equations. Given basis T_i of ker S(C), write B=Σ_i u_i T_i. The 135-vector S(B_x)B is quadratic in u_i. Let R collect the coefficients indexed by u_i u_j for i≤j. If adjoining the columns of R raises rank by the number of these products, all products must vanish at a solution. In particular B=0.

## Exhaustion of the family by symbol minors

The two independent reflections of the y and z coordinates preserve f. The four character blocks of S(C) have shapes 12-by-9, 12-by-7, 12-by-7 and 9-by-7 with signatures respectively (0,0), (0,1), (1,0) and (1,1). Rows correspond to an output coordinate and a quartic monomial, columns to a base-derivative coordinate and a cubic monomial. All indices use lexicographically ordered nondecreasing tuples with repeated indices counted in each coefficient. The accompanying code computes the maximal minors in each block over the rational polynomial ring and retains a generating subset, with its row indices recorded in the JSON. Full row and column labels are recorded for each block. Prolongation uses exact rational row reduction.

If a≠0, normalize a=1 by scaling. This preserves the kernel and the dimension of the admissible two-jets after scaling the entire field. For (0,0) the maximal-minor ideal has Gröbner basis b c³, b² c², b³ c, so bc≠0 ensures full rank. The two single-odd blocks have unit ideal. For (1,1), two members of the basis factor as

    b⁴(b+1)(3b−1)/3,       −b³(3b²+3b−4c)/4.

With bc≠0, joint vanishing forces b=c=1/3. If a=0, normalize b=1. The four Gröbner bases are generated, respectively, by c³(c−1)²(c+1), 1, 1, c+1. Thus a possible defect requires c=1 or c=−1.

## Remaining exact prolongation ranks

The following are ranks over the rationals. The triples give (a,b,c) in the displayed cubic convention.

| Representative | Dimension of ker S(C) | Rank A | Rank [A R] |
| --- | ---: | ---: | ---: |
| (3,1,1) | 1 | 60 | 61 |
| (0,1,1) | 1 | 60 | 61 |
| (0,1,−1) | 2 | 60 | 63 |

All first-derivative coordinates vanish at each exceptional representative by the first-prolongation criterion. Orthogonal invariance of the quartic and covariance under nonzero scaling prove the stated result. The calculations cover every real parameter in this family. They leave general ternary cubics and general higher-dimensional fields open.

Reproduce with `python ternary-reflection-certificate.py` in this directory. The output is `ternary-reflection-certificate.json`, and the independently usable symbol/prolongation routines are in `ternary-prolongation.py`.
