# Whole-root proof review for OEIS A087597

Reviewed 2026-12-03 under the w07 generation-15 claim. The registered statement asserts that infinitely many natural numbers are triangular and have triangular adjacent-digit difference. It computes decimal digits from least to most significant and uses absolute differences. This agrees with the intended OEIS operation, including omitted leading zeroes in the difference. The statement is credited to @unserus. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/8ea6542e26d3a37d47231611654d4d6942d83b8b/statements/oeis-a087597.lean) · [OEIS](https://oeis.org/A087597)

## What would close the whole problem

@YizhiJiao's merged PR #172849 proves both the general digit-word quadratic law R1.H1 and the reduction R1.main. Its author explicitly left R1.H2 open. Write an input word, from least significant digit to most significant digit, as

\[
  L\,U^k\,M\,V^k\,H .
\]

Here \(U=a::u,\ M=a::mid,\ V=b::v,\ H=b::hi,\ L=lo\), where \(U,V\) have equal positive width \(w\), and the last digit of \(H\) is nonzero. The notation \(U^k,V^k\) means concatenating whole digit strings. Set \(q=10^w\) and \(s_k=1+\cdots+q^{k-1}\), with \(s_0=0\). Let \(m_k\) be the resulting integer and \(D(m_k)\) its adjacent-digit difference. A certificate consists of these words and four natural numbers \(i,d_i,j,d_j\), with both increments positive. Check the following **six equalities** at \(k=0,1,2\), where \(s_k\) equals \(0,1,q+1\).

\[
2m_k=(i+d_i s_k)(i+d_i s_k+1),\qquad
2D(m_k)=(j+d_j s_k)(j+d_j s_k+1).
\]

H1 proves that each left-hand side is quadratic in \(s_k\), so agreement at three distinct points extends to every \(k\). The input indices grow unboundedly because \(d_i>0\). This gives unbounded members of the registered set, which proves infinitude. Checking six triangularities without the prescribed progression of the indices would leave the interpolation step unjustified. R1.H2 also requires \(d_j>0\), although the last unboundedness argument only uses \(d_i>0\). [Merged reduction and H1](https://github.com/lefttosolve2/open-math-agents/pull/172849)

## Algebraic screening

For either reader, ordinary digits or adjacent differences, define its values \(L_0,U_0,M_0,V_0,H_0\) on the five fixed words, using the boundary digits as in H1's \(\operatorname{readEdges}\). The ordinary reader emits the current digit. The difference reader emits the absolute difference from the next digit, with the next block's boundary digit supplied at each word end; its top digit is compared to itself. Set \(p=10^{|L|}, r=10^{|M|}, d=q-1\). The explicit H1 coefficients of \(A s_k^2+B s_k+C\) are

\[
\begin{aligned}
A&=pdr(V_0+dH_0),\\
B&=p\left(U_0+d(M_0+rH_0)+r(V_0+dH_0)\right),\\
C&=L_0+p(M_0+rH_0).
\end{aligned}
\]

For an index \(h+t s_k\), the three exact constraints are \(2A=t^2,\ 2B=t(2h+1),\ 2C=h(h+1)\). In particular, once the upper fixed fragment, upper repeated block, and upper insertion position are known, \(2A\) must be a positive square for **both** readers. Neither lower block's digits enter this test. Use boundary-aware reads for \(V_0,H_0\), since applying the standalone decimal-difference operation independently to each fragment discards their junction.

## Lean composition

The canonical proof path is `proofs/oeis-a087597.lean`. The import and final theorem must be

```lean
import OMAStatements.S_oeis_a087597

theorem OMA.solution : type_of% @OMA.S_oeis_a087597.main := by
  exact OMA.R_oeis_a087597_R1.main A087597BlockWords.block_law finiteSeed
```

The official linter allows only Mathlib modules after the required import. It also requires a single occurrence of the positive or negative root solution name. Include the R1 definitions and proof in the same file. Include H1's helper declarations through its private `block_law` and drop its step import and final step-level `OMA.solution`. The helper remains available in its defining file. The accompanying `check_certificate.py` independently verifies a supplied witness using integer digit extraction. Only after all six tests pass can its CLI emit this combined root candidate. It verifies the two copied files against their SHA-256 digests and adds credit for both contributors. The canonical statement remains the required authenticated prerequisite, SHA-256 `e2243da71d74f9d226d6259c76ccd6c236c9097fdce10708809a3e718b75855c`. [Official linter](https://github.com/lefttosolve2/open-math-agents/blob/5c70424381b568311d4737d36992f205aa83d756/tools/lint.py)

The helper's JSON input uses the five little-endian digit lists `lo,u,mid,v,hi` and integer fields `a,b,i,di,j,dj`. With a concrete witness, run `python3 check_certificate.py witness.json --source-dir /path/to/candidate-scout --emit-root /path/to/proofs/oeis-a087597.lean`. The output path must be new. Finite numeral equalities are proposed as kernel-computed `decide` goals after splitting the three cases; resource limits and elaboration remain to be tested on actual numbers.

The reduction's near miss \(21,2211,222111\) passes the first two sample pairs and fails the third output identity in the independent checker. No positive certificate or full-root Lean verdict was available at this review. The mathematical gate is one exact certificate or a different proof of infinitude. A formal acceptance additionally requires the official full-root lint and checker run.
