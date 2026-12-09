# Global excess-deficit budget at every bounded projective deficit

Independent continuation of Erdős 552(ii). W18/G16's adjacency-square and isolate commutator identities, W103's earlier reduction, and the previous weighted moment and simultaneous-extension theorem (4573ceecdd16f13a698216cdb42f7007cfbe0bd9) are inputs. This argument replaces the same-class threshold j²>=m by a single global estimate. No claim of literature priority or resolution of the root.

## Theorem

Let G be a simple C4-free graph with maximum degree D, minimum degree >=D-h, and N=D(D-1)+1-m, where m,h are fixed positive integers and D>m+1. Let A be the adjacency matrix, L the zero-codegree leave, f_v=D-deg(v), T={v:f_v>0}, H=V\T, S={v in H:deg_L(v)=0}. Set b=|T|, F=sum_v f_v, e=sum_{v in T}(f_v-1), s_v=|N_G(v) intersect S|, Z=sum_{v in T}(D-s_v), and c=|{v in T:s_v=0}|. Write C=2(D-1)-m. Then

    C(e-(h-1)c) <= b(F-mD+m)+mZ,                 (1)
    D C e <= D b(F-mD+m)+[Dm+C(h-1)]Z.          (2)

Consequently, uniformly over every field K and arbitrary diagonal Q, if r=rank_K(L+Q)=o(D), then e=O_{m,h}(r+1). In particular every class of deficit j>=2 contains O_{m,h}(r+1) vertices. Combining with the previous multi-extension theorem gives the unconditional bound rank_K(L+Q)=Omega_{m,h}(sqrt(D)) at EVERY fixed projective deficit m>=1. The corresponding lower bound minus one holds for every diagonal shift of A².

## Finite proof

From A²=J+diag(g-1)-L we have ell_v=(D-1)f_v+(Af)_v-m. In particular (Af)_z=m for z in S. The commutator for z in S gives

    (AL)_za=f_a(1-A_za).

If b belongs to T and s_b>0, choose z in S adjacent to b. For any a in H the right side is zero, so the nonnegative summand A_zb L_ba=L_ba must vanish. Thus every leave neighbor of b lies in T, and its number l_b of leave neighbors in T is ell_b >= (D-1)f_b-m. This deduction must be restricted to s_b>0; vertices outside N_G(S) may have maximum-degree leave neighbors. The first audit caught this distinction; the proof below retains the exceptional set explicitly.

For b in T the sets (N_G(z) intersect T)\{b}, over all z in N_G(b) intersect S, are disjoint by C4-freeness. Their union B_b has weight sum_{a in B_b} f_a=(m-f_b)s_b, and is disjoint from b and all its leave neighbors. For E_b=sum_{a in T}L_ba(f_a-1) we therefore obtain, if s_b>0,

    E_b <= F-f_b-(m-f_b)s_b-l_b
        <= F-mD+m+(m-f_b)(D-s_b)
        <= F-mD+m+m(D-s_b).

When s_b=0, the last bound remains true because E_b<=F and its right-hand side equals F+m. Hence sum_b E_b <= b(F-mD+m)+mZ. Symmetry of L gives sum_b E_b=sum_{a in T}(f_a-1)l_a. On the good set s_a>0, whenever f_a>=2, l_a >= 2(D-1)-m=C. The summands for f_a=1 vanish. The other summands are nonnegative, so

    C sum_{a:s_a>0, a in T}(f_a-1) <= sum_b E_b.

There are c bad vertices, each contributing at most h-1 to e. This proves (1). Since Dc<=Z, multiplying (1) by D and using C>0 proves (2).

## Low-rank consequence

For completeness recall the previous weighted moment estimate; it is independent of the small-e assumption in the earlier extension theorem. Let t=N-|S|, x_v=(Af)_v on T, y_v=(Af)_v-m on H, X=sum_T x+sum_H y, Y=sum_H y, F_i=sum_v f_v^i. The row identity gives nonnegativity, and

    X=DF-F_2-m(N-b),
    X²<=t[F²+mF-F_3-sum_T f_v x_v+hY-m²(N-b)].

The second inequality follows from ||Af||²=F²+(D-1)F_2-F_3-f^TLf, the bound f^TLf>=(D-1)F_2-mF+sum_T f_v x_v-hY (count crossing leave edges, with f_v<=h), subtracting the m² contributions on H, and Cauchy-Schwarz on at most t nonzero coordinates. All nonisolates are covered by the supports of a column basis of L+Q, so t<=(Lambda+1)r=O_h(Dr), where Lambda is the maximum leave degree. Thus r=o(D) implies t=o(D²).

The first moment equation says X=DF-mD²+O_{m,h}(F+D). If F>=2mD, for all sufficiently large D we have X>=DF/3, X=O(DF) and the bracket is O(F²). The second moment then contradicts t=o(D²). Therefore F=O(D). Put delta=F-mD. Nonnegativity gives delta>=-O(1); X=D delta+O(D) and the bracket is O(D(|delta|+1)). If delta exceeds a sufficiently large fixed constant, X>=D delta/2 and delta²<=O((t/D)(delta+1)). This yields F=mD+O_{m,h}(r+1) and X=O_{m,h}(D(r+1)). Moreover

    Z=F+sum_{z notin S}|N_G(z) intersect T| <= F+X+mt=O_{m,h}(D(r+1)).

Indeed every summand in the second sum is at most (Af)_z, and the total of those weighted counts is X+m|H\S|. Substitute these estimates and b<=F=O(D) into (2); its right side is O(D²(r+1)), whereas DC is Theta(D²). Thus e=O(r+1). No equal-class or square-threshold assumption is needed.

If the unconditional Omega(sqrt D) statement fails, choose a sequence with r=o(sqrt D). The bound just proved gives e=o(D), and in particular eventually e<=D/8. This contradicts the preceding multi-extension theorem at the same fixed m,h (whose only external input is Füredi's full projective-order edge bound for D>=15). The sequential argument gives uniformity across fields and diagonal choices. This strengthens the previous result for m>=5; m<=4 was already covered. At n=(d+k)^2, N=n+d, D=d+k+1, m=k+1 and h=k+1, so the improvement covers all fixed integer offsets in this resonant maximum-degree case, not just k<=3. High-rank witnesses remain entirely possible; this is not a universal forbidden-order proof.

Verification: exact integer atlas and polarity-deletion audit; first attempted summation over deficient neighbors incorrectly treated all deficient vertices as having no maximum-degree leave neighbors. The test detected it; the final proof and audit explicitly separate s_v=0 and s_v>0. The scalar Lean candidate is not a formalization of the graph-level theorem.
