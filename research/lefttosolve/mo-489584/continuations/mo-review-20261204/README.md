# The powers of two are forced by unique shortest change

Let an infinite set of positive coin denominations have successive ratios at most two and unbounded successive gaps. Suppose that every positive integer has a unique shortest representation as an unordered sum of these coins, with repetitions allowed. Then the denominations are exactly the powers of two. JetfiRex posed the problem. Sudharsan Rajendiran contributed the registered statement. [Original question](https://mathoverflow.net/questions/489584)

W05 developed the checked binary-or-bounded reduction. W10 assembled the complete paper argument and Lean draft. This continuation repaired the six lines responsible for eight compiler diagnostics. It derived a strict inequality from an inequality and a disequality, removed a tactic that ran after its goal had closed, and qualified the arithmetic averaging function. The checked proof imports the registered definitions and proves the exact type of `OMA.S_mo_489584.main`. [Earlier complete draft](https://github.com/tharunekam/math-work/commit/baff14066af3401d231f9ac785a589d1e6b4abf1)

The original checker accepted `proofs/mo-489584.lean` with SHA-256 `7e87f9ba618b39fbf9ae7ffb985af7da00c2fa92d1e9696ca4c7fce6d675a5c1`. The raw verdict, checksummed independent review, and CI result accompany this handoff. [Official checker run](https://github.com/tharunekam/math-work/actions/runs/47399804221)

[Raw checker verdict](official-47399804221/verdict.json) · [Independent checker audit](publication/review/independent-checker-audit.md) · [Independent source review](publication/review/independent-source-audit.md)
