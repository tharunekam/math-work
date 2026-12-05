# All positive inputs for prescribed model 11522

For $(a,b,c)=(699,1028,103787)$, the complete list of positive integers $x$ for which $(1+ax)(1+bx)(1+cx)$ is a square is $1,8$. Their positive square roots are $273420$ and $6180265$.

Writing the three factors as a squarefree multiplier times a square gives sixteen candidate triples after the standard divisor constraints and simultaneous congruences. Modulo $233$, the first factor equals $1$. The first multiplier must therefore be a quadratic residue modulo $233$, which removes eight classes. The verifier enumerates all eight remaining classes and replays 676 generalized-Pell orbit intersections by an explicit Matveev bound. Its primary 1024-bit logarithm intervals and independent 1056-bit intervals give the same exclusions.

| Original squarefree multipliers | Orbit pairs | Largest exponent checked | Positive inputs |
|---|---:|---:|---|
| 1, 1, 1 | 567 | 3 | |
| 1, 34253, 34253 | 9 | 1 | |
| 7, 21, 3 | 45 | 1 | 1 |
| 7, 719313, 102759 | 27 | 1 | |
| 799, 141, 51 | 9 | 1 | |
| 799, 4829673, 1746903 | 1 | 1 | |
| 5593, 329, 17 | 9 | 20 | 8 |
| 5593, 11269237, 582301 | 9 | 1 | |

The proof of the exponent bound is in the sibling projective-grids/CompleteThreeFibers.md. Five rows use the coefficient order $(1028,699,103787)$ to shorten the periods. For $b<c$ write $H_1=2abx+a+b$, $H_2=2acx+a+c$, $k_1=|b-a|$, $k_2=|c-a|$. Then $cH_1-bH_2=a(c-b)>0$. Both coefficient orders satisfy $ck_1<bk_2$ and $cH_1<2bH_2$ at $x=1$. The last inequality persists for $x\ge1$ by its linear coefficient. For $Z_i=H_i+\sqrt{H_i^2-k_i^2}$ these give $cZ_1>bZ_2$ and $cZ_1<4bZ_2$. The estimate $0<cZ_1-bZ_2<2a(c-b)+bk_2$ follows from $0<2H_i-Z_i\le k_i$. Thus the same linear-form bound applies with these absolute differences.

The census records this index as an effective Pell-orbit proof. It does not require a fourth independent Mordell–Weil generator. Run node verify_norm_cover_11522.mjs in this directory to reproduce the complete receipt.
