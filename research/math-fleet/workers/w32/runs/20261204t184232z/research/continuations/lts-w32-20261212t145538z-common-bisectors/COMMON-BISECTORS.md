# Tilted reciprocal common-bisector construction and weighted secant obstruction

Research only, exact target Erdos661.erdos_661. Scoped run lts-w32-20261212t145538z-common-bisectors, starting head 13a7d8acc4f50ff3c361973aea3e966e49279571. Operations generation 149 remains live (expiry 15:19:36 UTC on 2026-12-12) at registry recheck; legacy registry has no exact target or w32. Shared STATE, CLAIM, aggregate and ownership untouched. Worker-level STATE and CLAIM, PLAN, RESEARCH_OVERVIEW, main guides, pinned statement, prior reciprocal sources and manifest inspected. The committed 47454568642 and 47457039329 receipts report successful research compilation, no official root check, pinned Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. 854-declaration run 48973042367 verify job 150628026970 read back as completed success; no fresh log or ZIP audit. Official target page still open December 12.

## 1. Reciprocal pins on a line: arithmetic restriction

Let a be a Gaussian denominator with odd squarefree norm q=N(a)>1. A nonzero integer Gaussian normal u specifies a line Re(conj(u) z)=t=r/s in lowest terms, s>0, containing z=-1/a. Then -s Re(u a)=rq, so s|q. For each p|q/s, p does not divide s (squarefreeness), and Re(u a)=0 mod p. In ordinary coordinates ax²+ay²=0 and ux ax-uy ay=0 imply ax²(ux²+uy²)=0, and ax is nonzero at such a prime (otherwise ay also zero, contradicting squarefreeness). Thus p|N(u), and q/s|N(u).

For a set of pins on this line, s divides their common norm gcd H, so L/H divides N(u), where L=lcm of their squarefree norms. In particular if all q are coprime to N(u), every q=s, and there are at most two actual points on the line (circle centered at zero intersected with a line; for distinct norm classes at most one). This explains the failed clean-normal experiment bisectors.js: with u=gamma, t=-1/H0 and all q coprime to G=N(gamma), the pin norm would have to be H0. The seven enumerated divisor pools yielded zero accepted pins or pairs. This is a negative finite search, not proof every choice has no pins.

## 2. Simultaneous tilted mixed-copy collisions

Take gamma=19+12i, G=505=5*101; rho=gamma/conj(gamma). Let v be a squarefree Gaussian product of auxiliary split factors disjoint from G. Set u=gamma*v, A=conj(gamma)*v, T=N(u)=N(A). Use the common line Re(conj(u) z)=-1. For any z with N(z)=T for which a=(z+conj(u))/2 is an integer Gaussian denominator, completing squares gives N(a)=Re(u a). Hence -1/a is on that line.

For a Gaussian divisor U of rational T, put V=T/U, b=(U-A)/2, c=(conj(V)-A)/2, retaining only integral nonzero b,c. The product identity
 (2b+A)(2conj(c)+conj(A))=T
implies conj(A)/conj(c)+A/b=-2 by expansion and division by 2b conj(c).

Reflection in the line Re(conj(u) z)=-1 is z -> -2/conj(u) - (u/conj(u))*conj(z). As rho*conj(u)=conj(A) and u*conj(rho)=A, the equation says that rho/conj(c) is the reflection of rho/conj(b). Thus for EVERY retained pin a and EVERY retained pair (b,c),
 |1/a+rho/conj(b)|²=|1/a+rho/conj(c)|².
This is common-bisector construction, not isolated fixed-rotation search. Auxiliary normal primes deliberately overlap pin norms, as section 1 requires. Use U=gamma*d where d ranges over all divisors of rational N(v), with units and bounded norm ratio. Circle pins arise from the same enumeration N(U)=T. Retain distinct odd squarefree norms coprime to G via greedy selection of disjoint pairs and pins.

Concrete auxiliary factors (-5-8i),(3+2i),(9+4i),(-29-46i) have prime norms 89,13,97,2957. They include factors of (1-212i)/gamma=-5-8i, (1+798i)/gamma=19+30i, (1-1222i)/gamma=-29-46i. This produces three pins in the largest normal. Squarefree screening is finite, not an asymptotic squarefree-values claim. Distinct base norms and freshness of gamma ensure no coincident or opposite endpoints in W=gamma B union conj(gamma B), A_pts={M/w}, B_pts=-A_pts, M=lcm N(w). Each odd prime in M is genuinely active because both orientations occur; exact spectrum gcd 2 or 4 is checked. All tested normalized radius ratios R²/M²=1/(gcd * G * min N(b)) are <1. The control gamma'=21+8i has the same G (flips prime 101); preserves each endpoint radius, conjugate/antipodal symmetry and cardinality. No claim of growing weighted prime mass for finite pools.

## 3. Complete palettes and audit

tilted.js executes full Cartesian integer distance enumeration for both colors and separate reduced-rational replay. tilted.json records every denominator, pin, pair, full palette and pin counts, radius ratio. No mixed edges omitted. 103080 full mixed edges per implementation across 38 constructed/control configurations; 418 selected pin-pair equalities, none in controls. Largest n=102, three pins and 24 pairs, K=2579 vs 2651; all 72 savings accounted for by selected equalities. All tested complete palettes satisfy K_control-K_constructed=p*t; not every control is fully generic, so the stronger assertion K_control=m(m+1) is false (initial audit rejected it). The constructed min pinned palette at n=102 is 78. No macroscopic gain.

The additional audit re-reads committed tilted.json and uses direct rational labels (no Cartesian scaling and no reconstruction of W). It checks 25770 representative label computations (two per ordered base pair), 418 selected equalities and 182 weighted secant certificates. Arithmetic replays and proof review by same worker, not external reviewer.

## 4. Weighted actual common-bisector budget

Fix distinct reflected pair b,c of clean base denominators, Q=N(b), Q'=N(c), and at least two clean pins with squarefree norms q_i coprime to G. The bisector of distinct mixed targets rho/conj(b),rho/conj(c) has rational offset and Gaussian normal proportional to u0=gamma² b c conj(c-b): their difference is u0/(G Q Q'). Section 1 gives L/H|N(u0)=G² QQ' N(c-b). Put D=(L/H)/gcd(L/H,GQQ') (squarefree). Then D|N(c-b).

The actual mixed-copy equality also forces gamma|b-c. Multiply mixed squared label by G: at pin a the expression is
 (G(P+Q)+2Re(gamma² a b))/(P Q), P=N(a).
Modulo gamma all rational denominators are units, and this reduces to conj(gamma)²/(a b), because P Q=ab conj(ab). Equality with c gives b=c mod gamma by cancellation. Thus G|N(b-c). Since gcd(D,G)=1,
 G D | N(b-c) <= 4 R_B²,
where R_B bounds the absolute values of denominators b,c, not reciprocals. Each distinct private pin prime absent from other pin norms and the target pair consumes part of the multiplicative denominator secant budget. With one pin L/H=1. This is an actual restriction independent of genericity; applies pair by pair for varying target norms. Audit verifies exact divisibility, Gaussian lock and complete attained savings. No global asymptotic bound without distribution assumptions.

A single common-bisector mechanism cannot itself solve the root: if its pin population is a positive fraction of n, a distance circle intersects the line at most twice, so K is at least half that number. If pin count is small, p*t prescribed pair equalities account for a correspondingly small fraction of a quadratic mixed palette. This does not rule out many interacting bisectors with distinct pin subsets. Next: distribute many such lines with overlapping actual pin memberships under the weighted secant budget.

## 5. Scope

The elementary Lean file isolates the isotropic-normal identity, completion of squares and equal-distance midpoint identity. Uncompiled (no local Lean; live foreground owns aggregate); no official checker asserted. Prime factors, caps, controls chosen by worker. First clean-normal choice failed, corrected via tilted normal. Trial cap 4e12 on base norms (integer factorization through square root), norm ratio bound 16. No external reviewer, site claim, or submission. Root open.
