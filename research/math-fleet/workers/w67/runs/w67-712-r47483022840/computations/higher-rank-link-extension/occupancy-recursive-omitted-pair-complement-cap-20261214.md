# Complement-capped degree envelope and refined-rate graph optima

Work only within the repeated-fibre lower construction q=r+2. On the v nonisolated labels of the omitted-pair graph H, let m,w,t denote its edges, wedges and triangles. Its complement K has M=binom(v,2)-m edges, wedge count wK and triangle count tK. Since H has no isolated labels on this vertex set, every degree of K is at most c=v-2. The degree sum of K is 2M. For v>=3, write 2M=uc+j (0<=j<c). Convex transfer for binom(d,2) gives
  wK <= U=min(u binom(c,2)+binom(j,2), binom(M,2)).
The transfer is valid since all complement degrees are in [0,c], and moving one unit from a positive smaller degree to a larger unsaturated degree increases the sum. The second bound counts pairs of edges.

For each label with degree d in H, its complement degree is v-1-d. Expanding binom(v-1-d,2)=binom(v-1,2)-(v-2)d+binom(d,2) and summing gives
  w = wK - v binom(v-1,2) + 2m(v-2).
A triple is a triangle in H iff it contains zero edges of K. For j=0,1,2,3 complement edges its indicator is 1-j+binom(j,2)-1_{j=3}. Each complement edge belongs to v-2 triples, each wedge to one triple, and each complement triangle to one triple. Hence
  t = binom(v,3)-(v-2)M+wK-tK.
Consequently, if W0 is the previously proved capped degree-excess bound, set
  W=min(W0,U-v binom(v-1,2)+2m(v-2)),
  T=min(floor(W/3),binom(v,3)-(v-2)M+U).
Then w<=W, t<=T. For v=0,2 the exact W=T=0 applies; v=1 is impossible. With the prior graph score B(v)+mL+wD+tE and D,E>=0, this gives the directed upper envelope B(v)+mL+WD+TE for every graph. This strengthens the previous envelope, including dense graphs. The two complement identities and both bounds are independently exhaustively tested on all graphs with <=6 labels, restricting to no-isolate graphs for the cap.

At the independently refined partition rates, evaluate all feasible v,m via directed 65-digit signed rational intervals, and compare with feasible sparse, clique, star and clique-tail graphs. The selected graph's 50-digit floor strictly exceeds the upper endpoint for every other (v,m); at its own pair the envelope is attained, proving a global optimum over omitted-pair graphs at these fixed rates. All seven previous profile-rate floors reproduced exactly. The earlier cap alone also suffices for all seven rows; the complement cap strengthens individual envelopes, not the number of certified optima in these examples. At ranks five and seven, sparse graphs on all labels (one path of length two and disjoint edges) strictly improve the earlier pinned graph. At ranks six, eight, ten perfect matchings remain optimal; rank nine uses a path and matching, rank eleven a complete graph. Neither unrestricted Turan densities nor global optimization over rates/fibre counts is claimed.

- r=5: signature 7,4,1,0; 52785697792760322838865793126394304465159941413251/10^50; other-pair upper ceiling 52587207611460691095278235031361920143217603466346/10^50.
- r=6: signature 8,4,0,0; 56113659414405914526581841685637156620422670881733/10^50; other-pair upper ceiling 55993876957415859994405394419467064720429291724704/10^50.
- r=7: signature 9,5,1,0; 58389013771918329512677097175268439387621217087215/10^50; other-pair upper ceiling 58361901039097434433605478571511227844921880796500/10^50.
- r=8: signature 10,5,0,0; 60781123691629910332664045496183391397599273751113/10^50; other-pair upper ceiling 60769643458376007769619598641976950690919284367708/10^50.
- r=9: signature 11,6,1,0; 62853105789820438178796180706490339222565932881790/10^50; other-pair upper ceiling 62850232593414477914889978306208477112155452970341/10^50.
- r=10: signature 12,6,0,0; 64758174335331516882003374067829284093492428614853/10^50; other-pair upper ceiling 64757215591843113717131339647881745540877404970521/10^50.
- r=11: signature 13,78,858,286; 66615640007458462573453889201322304652987262700187/10^50; other-pair upper ceiling 66609865615334153720309402333464264043127603408304/10^50.
