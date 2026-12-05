# Terminal descent on the trace-zero surface and diagonal classes

At every odd principal level n≥5, if at least two thirds of the projective farthest matrices have trace zero, the original signed terminal sphere is no larger than the preceding one. If all projective farthest matrices have trace zero, the original signed terminal sphere is at most half the preceding one. The conclusion is for the registered S,S⁻¹,T,T⁻¹ metric on SL₂(Z/n). Trace zero is well-defined on the projective sign quotient.

The more precise estimate includes nontraceless diagonals and counts frontiers of explicit translation-conjugacy orbits. Let F be the projective terminal sphere, t the positive translation and z the number of elements of F with trace zero. Among these, let z₀ be the number of diagonals. Let h be the number of further, nontraceless diagonal points in F, and h₀ the number among these that are scalar matrices. There are v=|F|−z−h other points. Finally let E count ordered pairs (q,ε), ε=±1, with q∈F traceless, q₂₁≠0, and tᵋ q t⁻ᵋ∉F.

Write f_G,p_G for sizes of the last and preceding signed spheres. If the two diameters coincide, put m=f_G−2|F| as in monomial-terminal-descent.md. Then

    p_G ≥ 2(2z+z₀+E+4h−h₀+m−v),
    p_G−f_G ≥ 2z+2z₀+2E+6h−2h₀+m−4v.

A larger signed diameter already implies p_G≥2f_G. Thus the first displayed estimate gives the initial two-thirds and full-traceless assertions irrespective of diameter extension. It may also certify descent at smaller traceless fractions.

## Successors compared by their traces

First take a traceless farthest matrix q=[a,b;c,−a] with c≠0, considered up to its global sign. The two right translations Y=q tᵋ have nonzero lower-left entry c and satisfy tr(Y)=εc. This determines the sign ε uniquely since 2 is a unit. Recover q by removing tᵋ on the right. These give two distinct nontraceless, nondiagonal candidates per point, including at composite odd residues where c need not be a unit. The equality test uses only 2c≠0.

The left-translated point Y=tᵋ q has the same two properties c and tr(Y)=εc. These candidates are again distinct over all (q,ε). It was already counted by the right operation exactly when the uniquely recovered right parent Y t⁻ᵋ=tᵋ q t⁻ᵋ is in F. Its conjugate remains traceless and has the same lower-left entry. Thus E is precisely the number of new left candidates.

Next suppose q is upper triangular and traceless. Write q=[a,b;0,−a], so a²=−1. The diagonal aD, D=diag(1,−1), is a strict local maximum in both translation directions and in the projective rotation direction. Here is a direct verification. It normalizes the marking, fixes s by conjugation projectively, and inverts t. It is neither a projective translation nor a power of s, so a geodesic includes both types of letter. For any chosen letter j in that spelling write aD=p j w. The equally long spelling (aD w (aD)⁻¹)p j ends in j. Marking reflection by D fixes aD and exchanges the two translations, giving both as predecessors. In particular b=±a cannot occur at a farthest point: this would put q exactly one translating step below aD.

If b≠0, take the two actual rotation neighbors

    q s = [ b,−a; −a,0 ],       s q = [ 0,a; a,b ].

They are nontraceless symmetric matrices, uniquely distinct over all such parents by the location of their zero diagonal entry. Their trace b is not ± their lower-left entry, since b≠±a. They are therefore disjoint from all the preceding translating candidates, up to projective sign as well. If b=0, take instead both right translations of aD and its right s-neighbor. They are genuine predecessors by the strict local argument. The first two are upper triangular and traceless, and the third is antidiagonal and traceless, disjoint from all previously counted nontraceless images. Distinct diagonal parents recover from the displayed entries. This yields 2z+z₀+E distinct candidate matrices from the trace-zero part.

Each nontraceless diagonal parent contributes the four left/right translations from the monomial theorem, or two of them and its genuine lower right s-neighbor in the scalar case. All translating candidates in this part are nontraceless upper triangular with nonzero upper-right entry. None occurred above. A right s-neighbor of a nontraceless scalar is traceless and antidiagonal. It is different from the right s-neighbor of any aD because removing the same s recovers the parent. This gives 4h−h₀ candidates. All candidates counted so far are non-pure projectively. Any that are traceless were explicitly proved to be predecessors. Any remaining ones that may still be in F are nontraceless and nondiagonal. Thus there are at most v such high exceptions in total.

## Delayed arrivals and the level threshold

The signed/projective lift argument in monomial-terminal-descent.md gives m further possible pairs of signed predecessors, over t^k s=[k,−1;1,0] for the m different delayed signed farthest elements −T^k. These matrices are not symmetric for odd n, so they do not coincide with any rotation image from an upper-traceless parent with nonzero b. They cannot coincide with the upper triangular candidates, or with a normalizing diagonal's right rotation because its parent then would be a pure t^k. Coincidence with an image from the first traceless family would force k=±1, from tr(Y)=±Y₂₁. But |−T^±1|≤3, whereas the diameter here is at least four. Indeed t^i s t^j, over all i,j mod n, are n² distinct projective matrices (their common lower-left entry is 1), and a trivalent radius-three ball has at most 22 elements. For n≥5 we have n²≥25. The delayed point for k=0 would likewise have signed distance at most two. Thus all m extra candidates are distinct, non-pure, nontraceless and nondiagonal. The same single pool of at most v high exceptions covers them as well.

Every remaining projective candidate lies exactly one rank below the common diameter by projective adjacency or signed adjacency to the corresponding extra high. Each supplies two signed predecessors, since its non-pure class has equally distant signed lifts. This proves the estimates.

The exact matrix census checks the displayed bound at every odd level 5,…,101. Including the separately controlled diameter extension, the criterion alone certifies signed descent in 27 of these 49 levels. At n=11 only 6 of 20 projective highs are traceless; the four extra diagonals and eight conjugacy exits still give 52 signed predecessors as a lower bound. At n=51 four of eight are traceless and the eight conjugacy exits give 24 signed predecessors. These are direct terminal comparisons. The general middle-rank and unconstrained terminal comparisons remain open.
