# Beal H1 local models and residues as of 9 December 2026 04:31 UTC

The registered statement remains open. All source revisions below are worker research, and no upstream proof PR has been opened for them.

## What the five-adic argument now derives

The signed congruence Y⁴∈{11,21} modulo 25 makes −12Y a non-fifth-power unit. Earlier Kummer-field and root matching work gives a wild order-five action on the five clustered branch roots. On the characteristic-five geometric model y²=x⁵−x+c, a translation T sends horizontal point ideals cyclically. Their product is precisely the principal ideal (y−v) for every (u,v). The proof uses the factorization ∏(x−u−j)=(x−u)⁵−(x−u), with j in F₅. The reflection Q sends x to r−x and y to i y, with r⁵−r=−2c and i²=−1. It satisfies TQT=Q, while Q² is the hyperelliptic involution.

The geometric coordinate ring is a genuine quadratic algebra over k[x]. Its norm has terms of opposite polynomial degree parity. Each closed point ideal is an explicit evaluation kernel. At (u,v) the local parameter is y−v, since (x−u)((x−u)⁴−1)=(y−v)(y+v) and the parenthesized factor on the left is a unit there. The local DVR criterion and norm of the point ideal now give principal translation norm for every nonzero ideal in the geometric affine ring. The irreducibility obstruction on a rank-two residual representation is a separate lemma: on any common eigenline the reversal forces the translation eigenvalue to have square one, which contradicts its zero quintic orbit sum when p≠5.

These steps still require the local action on the Néron model and the comparison of its Jacobian torsion with the global Frey residual representation. The passage to a level-lowered form and elimination of non-CM forms are also unresolved.

## Other checkpoints

* Latest wild and tame CM exclusions at 3: f3797fc3fc596e3b1b06674efd1577c4e446c7b9 and 15dfd35f8aca5f998e0f02e7bdde9294083a4f73. The tame case uses the commutative centralizer of a nonscalar 2-by-2 matrix.
* Alternate odd-Z irreducibility route through Frobenius at 2 and the golden unit norm: 33c83bc76c3ad8b8001c7807848eee1580742a8d.
* Five-adic ring, curve actions, point ideal norm and finite-field calculations: dfa5278dfb5595f031eda79fae3c1d5080618512.
* Geometric Dedekind and all-ideal norm sources: d63253f99153fe2117af2444cfa5f02559dd829d.
* Earlier targeted native compiler runs on exact immutable source groups: 48219374506, 48220878841, 48222901664 and 48225016334. All four were queued when last checked at 04:31 UTC. Earlier run 48211736988 failed before compiling any proof because the cache was invoked with a slash-form module path. The replacement workflows use dotted module names.
* Finite-field evidence covers 393775 horizontal product identities and 31550 tame reversals over F₅, F₂₅ and F₁₂₅. The separate JSON stores the exact distributions. These counts give no Lean checker exit status.
