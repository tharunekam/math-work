# A kernel proof on the six-by-six recurrence

For every complex \(z\) with \(|z|\le123/20\), **every** array satisfying the literal Wästlund rank-six square recurrence with \(L_{00}=1\) satisfies \(L_{66}\ne0\). In \(u=z/6\) this is the closed disk \(|u|\le41/40\). The conjecture asks about \(|z|<6\) on this square. The larger radius here concerns the algebraic recurrence, including points at which the original positive integral need not converge. The exact sharp square numerator radius, known separately by an ordinary certificate, is approximately \(1.0278442656942166\) in \(u\); \(41/40=1.025\) stays inside it.

**Exact elimination.** [RankSixSquareRecurrence.lean](../lean/RankSixSquareRecurrence.lean) reads the 27 off-diagonal and diagonal equations at the 6-by-6 specialization. A linear combination checks the exact identity
\[
D(u)L_{66}=7222041363087360000\,p(u).
\]
Here \(D\) is the explicitly scaled pivot product and \(p\) is the primitive square numerator. No division by \(D\) is used in passing from \(p(u)\ne0\) to \(L_{66}\ne0\). This matters at the first pole \(u=1\).

**Disk proof.** [RankSixSquareSchur.lean](../lean/RankSixSquareSchur.lean) rescales the polynomial to the unit-disk variable \(w=40u/41\). Fifteen exact integer Schur steps establish nonvanishing. For a polynomial and its reversal, the maintained condition is \(U\ne0\) and \(|V|\le|U|\). For \(|w|\le1,\ |b|<|a|\), form \(U'=aU+bwV,\ V'=bU+awV\). The larger summand forces \(U'\ne0\); the identity
\[
|U'|^2-|V'|^2=(a^2-b^2)(|U|^2-|wV|^2)\ge0
\]
preserves the inequality. [SchurPair.lean](../lean/SchurPair.lean) proves that step once; all numerical instances, polynomial identities, and normalizations are verified in Lean. The proof uses neither a floating root finder nor an oracle for polynomial root locations.

**Verification.** [GitHub Actions 47316936615, job 144986277840](https://github.com/tharunekam/math-work/actions/runs/47316936615/job/144986277840) compiled the three modules above and the generic [CayleyModulus.lean](../lean/CayleyModulus.lean) module. All ten named declaration audits used only `propext`, `Classical.choice`, and `Quot.sound`. The complete raw verifier receipt is [square-six-lean-receipt.json](square-six-lean-receipt.json); its SHA-256 is `72eef233f96eb739d8596f8d85f3904dae4ce53820ee789b1874426f522ecc1e`. The [independent review](ROOT_SQUARE6_KERNEL_REVIEW.json) matches all four source-byte digests, all ten axiom lines, and the raw decoded receipt. This is a pinned research-kernel verdict, not acceptance of the general conjecture or a registration of a new upstream child.

To regenerate the two data modules from the integer numerator:

~~~sh
python generate_square_schur.py /tmp/RankSixSquareSchur.lean
python generate_square_recursion.py /tmp/RankSixSquareRecurrence.lean
~~~
