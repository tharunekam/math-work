# Unbounded prime-field roots (Schur reduction)

Scope: disjoint algebraic-profile evidence branch; foreground W50 owns the two general rare-distance assertions.

For a nonconstant integer polynomial f, choose a with c=f(a) nonzero. For B natural, set m=B!, and b=a+cmt. The difference-of-values divisibility gives f(b)=c(1+mtq) for some integer q. Nonconstancy allows t with f(b) unequal to c and -c (finite root sets of the two shifted polynomials). Thus r=1+mtq has absolute value unequal to one. Any prime divisor p of |r| must exceed B, since otherwise p divides m and hence would divide 1. Reducing b modulo p produces a root of f in ZMod p.

This is the missing arithmetic bridge from a real monogenic order to actual prime fields of unbounded characteristic, not merely algebraic closures. Once FinitePlaneTransfer.eventual_planar_profile is independently kernel-accepted, apply its threshold and this lemma to minpoly ℤ θ, and use FiniteFieldProfile.small_cast_ne_zero with K=ZMod p. This preserves the complete equality profile, injectivity and nonzero off-diagonal norms for arbitrarily large prime fields. It does not preserve ordering and does not assert that all finite-field profiles come from real configurations.

Independent exact JS replay: 1134 cases, 2268 congruences, 1134 prime-root checks, zero failures. Formal declarations are candidates until the pinned Lean job succeeds. No official upstream proof is claimed.

Foreground lease observed active until 2026-12-06T19:00:59Z (generation 1). W69 publisher reservation generation 4/ready unchanged; PRs 198111, 125812, 206831 still open. Nine/ten run 47653481868 succeeded; modular run 47523565083 succeeded. All-author audit 47521973029 cancelled; no signed filing attempted. No lease change or root status write.
