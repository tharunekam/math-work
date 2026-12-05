# Erdős 712. The two exceptional vertices have at most thirteen common neighbours

Assume a tetrahedron-free 3-graph H has 574 triples and 19 vertices. Suppose seventeen vertices have degree 90, and deleting any two of those leaves at most 404 triples. Use the finite bounds ex(14)=220 and ex(15)=275 for the tetrahedron. This is a conditional finite lemma.

Call the two other vertices u,v. On the seventeen low vertices take the old 3-graph F, the link graphs P and Q of u and v, and the set R of vertices forming a triple with both u and v. Write s=|R|. The two high degrees sum to 192. Consequently |P|+|Q|=192−2s and |F|=382+s. Between two vertices of R a pair can be in at most one of P,Q because the four vertices with u and v would form a tetrahedron. Other old pairs can each have two memberships. Relative to these capacities the total number of missing memberships is D=272−C(s,2)−(192−2s)=80+2s−C(s,2). Nonnegativity excludes 16 and 17.

For s=15, D=5. Complete every pair in R to one arbitrary colour if it has none, and all other pairs to both colours. Any old triple containing an outsider is then monochromatic in at least one colour. For that triple to lie in F, at least one of its needed colour memberships had to be missing before completion. Each of the five omissions covers at most fifteen old triples, counting the third vertex. Therefore |F|≤ex(15)+75=350, contradicting |F|=397.

For s=14 put O=V(F)\R, so |O|=3. For each low pair ab, c_H(a,b)≤10 since 574−180+c_H(a,b)≤404. Summing all codegrees of a low vertex r gives 180. The other sixteen low vertices account for at most 160, so c_H(u,r)+c_H(v,r)≥20. If r∈R this gives d_P(r)+d_Q(r)≥18, because the triple uvr is counted twice. This r has capacity 13+2·3=19 in P and Q. Thus r is incident with at most one missing allowed membership.

Let I count uncoloured pairs in R, J count missing memberships on R×O, and K count missing memberships on pairs in O. I+J+K=D=17, 2I+J≤14, and 0≤K≤6. Hence K≥3+I and I≤3. All J cross holes have different R endpoints.

Let F_j count the members of F containing exactly j vertices of O. Here F_0≤220 and ∑F_j=396. An outsider has no uvo triple. Its 32 potential P,Q memberships are all on pairs with a point in O, so d_F(o)=58 plus the number of its missing colour memberships. Summing gives F_1+2F_2+3F_3=174+J+2K. Subtract ∑_{j≥1}F_j≥176 to obtain F_2+2F_3≤J+2K−2. Substitution yields F_1≥178−J−2K+F_3=161+I−K+F_3.

An uncoloured R-pair is in at most three F_1 triples. For an R-pair of colour c, each outsider supporting an F_1 triple must be missing colour c at some endpoint. Each R vertex has at most one cross hole. Thus an R-pair supports at most one outsider, with a possible second only if both endpoints have cross holes at different outsiders. Partition the J defective vertices by their missing outsider, with sizes a,b,c. The number of cross-group pairs is ab+ac+bc≤floor(J²/3), since (a−b)²+(b−c)²+(c−a)²≥0. Counting all 91 pairs for the first possibility, including pairs for which it does not occur, gives F_1≤91+3I+floor(J²/3).

When K=3 we have I=0,J=14, and the two bounds give 158≤F_1≤156. When 4≤K≤6 we have J≤13−I, and for I=0,1,2,3 the quantity 3I+floor((13−I)²/3) is respectively 56,51,46,42. Thus F_1≤147 and F_1≥155. All possibilities contradict the existence of F. Hence s≤13.
