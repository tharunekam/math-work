# Independent review of the geometric inverse coefficient bridge

Repository: `tharunekam/open-math-agents`. Author: `/root/github_triage`.
Independent reviewer: `/root`. Native verification is pending.

## Verdict

The ordinary proof and its literal guard pass. The statement is valid for every actual unit U over integral formal power series with value 1-X^e, every positive e, and every k<=n. It neither assumes a coefficient expansion nor moves to a field.

## Argument checked

Let S=sum_{j=0}^n (X^e)^j and A=U^{-1}. The finite geometric identity gives (1-X^e)S=1-X^{e(n+1)}. Multiplying by A and using the actual unit law gives S=A-X^{e(n+1)}A. Since e>=1 and k<=n, the shifted remainder has coefficient zero at k. Coefficient linearity therefore gives coeff_k(A)=coeff_k(S). Reindexing the finite range by Fin(n+1), expanding powers, and comparing coefficients of X powers with polynomial monomials proves the required finite-polynomial expression.

The proof handles n=0 and k=0 correctly. The e>0 hypothesis is essential and retained. All subtraction and inverse identities take place over the integers. The guard repeats U,e,n,k, the exact value hypothesis, e>0, and k<=n without weakening them.

## API check

The current primary Mathlib documentation confirms mul_neg_geom_sum with arguments x,n; PowerSeries.coeff_X_pow_mul' at an arbitrary coefficient with its conditional cutoff; and Fin.sum_univ_eq_sum_range with arguments f,n. The unprimed shift lemma would have had the wrong index shape, but this source uses the primed statement. Polynomial.lcoeff and the power-series coefficient linear map support the two map_sum steps.

The original source and guard hashes are recorded in the accompanying JSON. No native Lean result or full target closure is claimed by this review.
