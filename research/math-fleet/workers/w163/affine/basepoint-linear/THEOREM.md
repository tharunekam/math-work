# Exact mixed rank for direction-wise affine binary lift graphs

Research-only support for W163, Erdős 161(i). It extends the binary lift and product-grid reductions at 2283081610dcee72d390baf383462b4d57ed6b24, the repeated-sum result at 5cc4ce03cbfacdc56436c88a065bd393f8c95daf, and the partial-flatness analysis at 7fa3e84d9b84f35992ff822f44e31767d6210d2f. W60's endpoint reduction and W163's earlier results are prior work. This is a restricted model calculation, not a solution of the $500 root.

## Model

Write W=F2^m. Independently for each nonzero direction u choose a uniform bit h_u and a uniform linear functional l_u on W with l_u(u)=0. Set g(x,x+u)=h_u+l_u(x), and g(x,x)=0. These choices parameterize precisely the symmetric graphs whose edge labels in each fixed direction are affine in the starting point. Each direction contributes m bits. The functions u -> l_u need NOT be linear. Translation of the whole graph preserves the uniform distribution.

For any basepoint x and directions u,v the mixed rectangle defect is

R(x;u,v)=l_u(v)+l_v(u).

This follows by substituting the four edge labels and cancelling constants and basepoint terms. Thus rectangle tests no longer depend on x, but do not automatically vanish. For a triangle on points x,x+u,x+w, translating by b changes its graph triangle sum by (l_u+l_w+l_{u+w})(b).

## Disjoint-span split theorem

Let A,B be nonempty layer projections, each translated to contain zero. Put U=span(A), V=span(B), d=dim U, e=dim V, and suppose U intersect V={0}. Write a=|A|, b=|B|, D_A={x+y: x,y in A, x!=y}, D_B analogously, p=|D_A| and q=|D_B|. The parts must themselves be compatible for the old template. As the old signs are translation invariant and graph translation preserves its law, independently translating the parts to zero is harmless.

The mixed rectangle tests are exactly l_u(v)=l_v(u) for all (u,v) in D_A x D_B. The variables l_u|V and l_v|U are independent uniform linear forms, since the directions are nonzero in disjoint subspaces. Their total dimension is pe+qd. The satisfying assignments have dimension de: they are precisely restrictions of one bilinear form C:U x V -> F2, with l_u(v)=C(u,v) and l_v(u)=C(u,v).

Proof: choose bases from D_A and D_B. The values on their basis pairs determine C uniquely. For each u in D_A, reciprocity against the basis of V forces l_u|V to be C(u,-), by expanding u in the basis of U and using the linearity of each l_v. The column statement follows symmetrically. Conversely every bilinear form gives a satisfying assignment. This proves the exact rectangle acceptance probability 2^(-pe-qd+de).

Conditional on all rectangle tests, the triangle sum on each horizontal row equals the triangle sum on the base row: for directions u,w,u+w in D_A, the change under b' in B is C(u+w+(u+w),b')=0. Similarly all vertical column triangles agree with their base column. Consequently there remain only two base triangle systems, one on A and one on B. Their variables h_u and l_u|U (annihilating u), or h_v and l_v|V (annihilating v), are independent of each other AND of the rectangle variables. This follows from the direct sum U+V and the independent choice of directions. Unused complementary coordinates are free.

Let r_A be the rank of the map from direction-affine graph parameters on U to triangle sums on A; r_B analogously. Let s_A,s_B be the old triangle-sign vectors on the two parts. Define I_A=1 if s_A belongs to the image of that triangle map, and zero otherwise; define I_B similarly. The exact mixed acceptance probability is

I_A I_B * 2^(-(pe+qd-de+r_A+r_B)).

Proof: the base triangle equations are independent affine systems with ranks r_A,r_B; consistent systems are accepted with probabilities 2^(-r_A), 2^(-r_B). The rectangle event is independent of both. Together these equations are precisely the 2+2, 3+1, and 1+3 tetrahedron tests. This factorization is valid for repeated differences *within* either part, unlike the distinct-pair simplification below. It does not assume the old triangle target is always feasible.

## Sidon parts: an unconditional no-gain theorem for this model

If A and B each have distinct nonzero pair sums (binary Sidon), then p=binom(a,2), q=binom(b,2). Each base edge has its own independent h_u. Thus the base triangle map is the ordinary graph triangle map on each part, of ranks binom(a-1,2) and binom(b-1,2). Every internally compatible old target is feasible, by choosing a primitive using a base vertex. The exponent is therefore

J = binom(a,2)*e + binom(b,2)*d - d*e + binom(a-1,2)+binom(b-1,2).

For a uniform unconstrained graph, disjoint spans guarantee injective grid sums and the earlier exact exponent is K=b*binom(a,2)+a*binom(b,2)-ab+1. Their difference simplifies exactly to

K-J = [binom(a,2)-(a-1)]*(b-1-e) + [binom(b,2)-e]*(a-1-d) >= 0.

All factors are nonnegative since d<=a-1 and e<=b-1. In particular, when both parts are affinely independent, J=K. Thus uniform independent direction-wise affine graph sampling cannot improve the mixed obstruction probability on ANY Sidon disjoint-span split, even for affinely dependent parts. It can only make such a split equally or more likely to survive. A nonuniform choice, shared spans, or repeated differences coupled to an inconsistent base triangle system is needed for a gain in this model. This is not an obstruction for arbitrary nonlinear graph choices.

## Remaining question: feasibility on repeated-difference parts

For arbitrary A, construct a matrix T of the old tetrahedron equations on line-sign variables, and G the direction-affine graph-to-triangle map. Let L map the line-sign variables to their triangle occurrences. A target s is feasible iff Ls lies in im(G). The codimension of feasible line signs is rank([G|L])-rank(G); internally compatible line signs have codimension rank(T). Feasibility implies compatibility, so the former codimension is >= the latter. Equality means all internally compatible old signs are feasible on that A.

An exact initial search found equality on all 22,698 anchored subsets of F2^4 of sizes 4 through 9 and on 1,500 seeded subsets of F2^5 and F2^6. This is finite evidence ONLY, not a theorem. A strict inequality would isolate a concrete obstruction not visible in the Sidon case. The proposed next step is to prove universal feasibility via extension of an edge primitive, or find a structured counterexample through larger sets with many parallel edges and linear dependencies among their starts.

The factorization and no-gain inequality above are proved algebraically. A direct GF(2) matrix audit and a narrow Lean parity helper are separate evidence, not a formalization of the entire theorem. No official checker or original-prize submission is appropriate here.
