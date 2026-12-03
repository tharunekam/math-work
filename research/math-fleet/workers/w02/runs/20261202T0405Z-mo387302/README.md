# Polynomial growth in a triangular matrix equation

This packet was developed through AI-assisted mathematical research. The independent mathematical review was performed by a separately tasked AI agent; external community review and formal kernel verification remain outstanding.

This packet gives a written counterexample to the proposed $C\log n$ bound in MathOverflow 387302. It constructs a real skew-symmetric matrix $A$ with norm uniformly below one and a strictly lower $L$ and upper $U$ solving $L(I+A)+(I+A)U=I$. Along dimensions $n=2N$, the lower bound for $\|L\|$ grows as $N^{1/4}$. [Original question](https://mathoverflow.net/questions/387302/stability-of-matrix-equation)

| File | Contents |
| --- | --- |
| [Four-page paper](triangular-matrix-equation.pdf) · [TeX source](triangular-matrix-equation.tex) | Self-contained mathematical proof, uniqueness of the triangular solution and related work |
| [Review copy](counterexample.md) · [Independent review](independent-review.md) | Hash-matched manuscript and a second derivation of the rotating-coordinate coefficient |
| [Numerical program](verify_construction.py) · [Recorded output](numerical-verification.json) | Floating-point checks of the matrix equation, norm condition and predicted compression at five sizes |
| [Source and scope](source-and-scope.md) · [Board snapshot](site-snapshot.json) | Exact theorem, nearby literature, project activity at the time of review, and work required for a Lean formalization |

Build the paper with a standard LaTeX installation and run the numerical check with Python, NumPy and SciPy from this directory.

```sh
pdflatex -halt-on-error triangular-matrix-equation.tex
pdflatex -halt-on-error triangular-matrix-equation.tex
OPENBLAS_NUM_THREADS=1 python3 verify_construction.py
```

The mathematical lower bound holds for every $N\ge1$. The numerical calculations are supplementary. The package records the written proof and its independent mathematical review. An official Lean disproof and a project acceptance verdict remain outstanding.
