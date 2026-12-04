# Primary-source review of the regular subcase

Review date: 2026-12-04. The question is whether square-free **regular**
spanning cube subgraphs are already known to have asymptotic density at
most one half.

## Sources inspected

* Zhou, Ma, Yang, Ren, Yang, and Li,
  [arXiv:2611.27284v2](https://arxiv.org/html/2611.27284v2): unrestricted
  finite and asymptotic bounds; no separate regular half-density theorem
  was located. The paper's text has no occurrence of “regular”.
* Balogh, Hu, Lidický, and Liu,
  [arXiv:1201.0209v2](https://arxiv.org/pdf/1201.0209): unrestricted flag
  bounds; no regular or minimum-degree subcase theorem was located.
* Baber,
  [arXiv:1201.3587v2](https://arxiv.org/pdf/1201.3587): the cube sections
  treat unrestricted edge densities. Section5.1.1 does discuss a reduction
  to almost-regular extremizers, but its stated scope is **forbidden
  covering3-uniform hypergraphs**. The proof removes a low-degree vertex
  and clones a high-degree vertex. It is not a regularization theorem for
  cube subgraphs, and this cloning operation cannot simply be imported
  into the cube problem.

The source search did not locate a primary theorem settling the regular
half-density subcase. This is not an exhaustive literature proof that the
subcase is open. The accurate working status is: **unresolved in this
research; no known reduction or theorem has been verified that permits
treating it as solved**.

## Exact conclusions that do not depend on a literature-status claim

The construction in `regularization-by-paired-matchings.md` proves that the
regular half-density statement is equivalent to the analogous
minimum-degree statement, and that uniform degree width `o(n)` can be
removed at dimension cost `o(n)`. It does not eliminate arbitrary degree
variation in an average-density extremizer.

The explicit radius-two patterns in `regular-star-local-obstruction.md`
show that all one-root link and energy conditions remain feasible at
degree ratio tending to `2/3`. Thus extending the normalization argument
requires compatibility across additional roots or faces, even when
regularity is imposed from the start.
