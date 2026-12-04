# Independent review of MathOverflow 518349

**Verdict.** The argument proves that for every positive modulus the graph is bipartite whenever it has no loops. This answers both questions, including nonsquarefree moduli and arbitrary gcd of the modulus and A.

## Source and admission check

[Original question by joro](https://mathoverflow.net/questions/518349/non-bipartite-graphs-with-edges-u-v-such-that-uvd-w-0-and-wd-2a-0). The posted equations quantify over the entire residue ring, and the absence of loops is an assumption on that ring. The intermediate residue w is uniquely determined. Substituting w gives the symmetric edge condition (uv)^E = c, where E is the positive product D D₂ and c = −A. The source showed no answers when consulted on 2 December 2026. Searches for the exact number 518349 returned no open or closed pull requests in either authorized repository. This check does not establish that the theorem has never appeared elsewhere.

## Independent verification

For N = 1 the unique vertex is a loop. For N > 1, the Chinese remainder theorem identifies global roots of y^(2E) = c with tuples of local roots in every prime-power factor. Consequently, if the global graph is loopless, some factor p^e has no local loop. Necessarily c is nonzero modulo p^e, since otherwise y = 0 is a local loop.

Suppose the global graph has an odd cycle. Its image modulo p^e is an odd closed walk. It need not stay a simple cycle, and the argument uses only the cyclic list of vertices and its edge conditions. Choose integer representatives x_i, and put s = v_p(c) < e for this factor. On each edge, x_i^E x_(i+1)^E ≡ c modulo p^e, so neither endpoint is zero modulo p^e and the valuation of the edge product is exactly s. Thus E(v_p(x_i)+v_p(x_(i+1))) = s. Two successive equations imply v_p(x_i) = v_p(x_(i+2)). Addition of two permutes all positions in an odd cyclic list, so the valuations have a common value t, and 2Et = s.

Write x_i = p^t u_i and c = p^s c₀ with u_i and c₀ units at p. Dividing each edge congruence by p^s gives u_i^E u_(i+1)^E ≡ c₀ modulo p^(e−s). Successive congruences permit cancellation of the unit u_(i+1)^E. Therefore u_i^E ≡ u_(i+2)^E, and oddness again implies that all these E-th powers have the same residue. In particular u_0^(2E) ≡ c₀ modulo p^(e−s). Multiplication by p^s yields x_0^(2E) ≡ c modulo p^e. This contradicts the choice of a local factor without loops. No odd cycle exists, and the finite undirected graph is bipartite.

The proposed alternative of constructing a global root also works. On factors where c is nonzero use the argument above. Where c vanishes use the zero root. The Chinese remainder theorem then supplies the loop. Using the same global cycle vertex as a root on a zero component would be unwarranted, and both versions avoid this error. The proof does not require a cyclic unit group and applies at p = 2.

## Practical scope

This is a mathematical and source-fidelity review. A Lean kernel verdict and a maintainer decision are separate checks.
