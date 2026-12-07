# Reaching the even boundary with Spencer's local lemma

Spencer’s 1977 application of the Lovász local lemma gives \(R(k,k)>n\) whenever
\[
 e\bigl(2\binom{k}{2}\binom{n}{k-2}+2\bigr)\le 2^{\binom k2}.
\]
The source declaration `ProbMethodCombinatorics.lt_ramseyNumber_of_local_lemma` is in the independently authored `yidiq7/ProbMethodCombinatorics`, commit `12a1781f83ae71745f9bf2ca67afb717125508e5`, `ProbMethodCombinatorics/LocalLemma.lean` SHA-256 `8277e910f726d4bd9c874c3b63a980e03c490c1de9d27f63e04c46972d7e7e2c`. The original project targets Lean 4.33.0. Our graph adapter imports that dependency by name. We record the required 4.33.1 replay separately. The GitHub repository reports no license identifier. No donor source is included here. [Spencer, Discrete Mathematics 20 (1977), 69–76](https://doi.org/10.1016/0012-365X(77)90044-9). [Zhao, MIT 18.226, Theorem 1.1.9](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec01-02.pdf). [Formalization at the cited commit](https://github.com/yidiq7/ProbMethodCombinatorics/blob/12a1781f83ae71745f9bf2ca67afb717125508e5/ProbMethodCombinatorics/LocalLemma.lean).

Take even \(k=2t+2\), \(n=k2^t\). Replacing \(e\) by \(3\) yields an integer criterion. A direct exact sweep of all 124 even orders from 2 to 248 verifies that its first success is \(k=248\). For every \(k\ge248\) the stronger sufficient factorial estimate
\[
144k^4(k^k)^2\le 8^k(k!)^2
\]
propagates from the direct 248 check. Indeed \(4(k+1)^k\le11k^k\) was proved previously. Since \(128(k+1)\le129k\) at \(k\ge128\) and \(121\cdot129^4\le128\cdot128^4\), we have \(121(k+1)^4\le128k^4\). Multiplying the estimates and canceling 16 leaves the factor 8 paid by the right-hand side at the next index.

For even \(k\), taking the positive square root gives \(12k^2 k^k\le2^{3k/2}k!\). Using \(k(k-1)\le k^2\) gives \(3k^k\le2^{3t+1}(k-2)!\). Put \(E=\binom{k}2\). Then \(6(E+1)\le3k^2\), \((k-2)!\binom n{k-2}\le n^{k-2}\), and \(E=t(k-2)+3t+1\). Together these give \(6(E\binom n{k-2}+1)\le2^E\), precisely the integer sufficient condition. Therefore Spencer's theorem reaches, at each even \(k\ge248\), the same \(k2^t\) target that fails the ordinary first-moment alteration certificate at every starting order. The existing field rigidity inequalities would give rank at least \(k/2\) over every field in every \((k,k)\)-critical graph, and the corresponding edit bounds. Kernel checking of the new proof compositions is pending. Erdős 77 still asks for the existence and value of a limit.
