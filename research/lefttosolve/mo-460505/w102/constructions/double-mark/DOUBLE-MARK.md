# Double-mark grids: a companion grid and 37 remaining four-support normal forms

Scope: the conditional regular F3^7 translation model with (v,k,m)=(2187,3,27), independent of any Bose embedding. Inputs: constructions/PARALLEL-GRIDS.md, GRID-ORBIT-BOUND.md, PROJECTIVE-TRIANGLE.md, CAP-SECTIONS.md. Not the registered theorem.

A free plane Q has a grid A+B for two long line families with disjoint 2D difference spaces. A rectangle is marked if both diagonal directions are short. Put Delta=sum(A)+sum(B). The center of the rectangle omitting a_i and b_j is a_i+b_j-Delta. A rectangle is marked iff its center belongs to Q: short joins supply the center; conversely an ordinary affine triple of center and opposite corners in Q must be short, since a nonshort such triple generates its vector-host coset. Earlier results bound the marks by two. Two marks cannot share an omitted row or column: two centers in that row lie on the translated geometric line a_i-Delta+B, and closure supplies the third center, contradicting the bound.

Normalize two marks to omitted pairs (0,0),(1,1). By translation and a linear coordinate choice take A={0,a,b}, B={0,c,d} with a,b,c,d independent. Put g=a+c, h=b+d, Delta=g+h. Q contains the nine grid points and centers -Delta,-h. Its four forced short directions are (a-b)+(c-d), (a-b)-(c-d), b+d,b-d.

The short lines {g,h,-Delta} and {0,h,-h} meet at h. Their directions g-h and h are short, so g and Delta are nonshort by the cap condition. The rectangle 0,g,-Delta,-h forces the companion grid C+D, where C={0,g,p}, D={0,-Delta,q} are the geometric lines through the indicated pairs. Indeed C and C-Delta and D and D+g are in Q, so the long-family grid involution makes C,D partners. Their hosts are distinct. Neither C nor D can have the host of A or B: g=a+c, Delta=(a+b)+(c+d), and all four summands are nonshort in their original distinct hosts (a+b,c+d are the omitted support vertices). Containment would force a common nonshort direction. Thus all four hosts are distinct, and their 2D support spaces are pairwise disjoint except zero.

Encode the first six F3 coordinates by little-endian ternary labels; a,b,c,d=1,3,9,27. Fix their span pointwise. p is represented by 0..80 or 81 outside the span. For p inside, q is represented by 0..80 or 81; for p outside, q is 0..242 or 243 outside the five-space. This exhausts relative positions, even in dimension seven. A long seed L consumes its three difference directions with defect sum(L); its entire support is nonshort. The join on x,y is -x-y+defect(y-x). Start with the eleven points, four shorts and A,B,C, close under assigned joins, check cap and prescribed-line consistency, and reject a closure of over 27. For every nonzero u the partial intersection {x:x,x+u in Q} has at most three points, since Q is free (it has shorts of different directions and is nonvector). Three such points prescribe a geometric line; if two have a known third point, add that point and its translate by u. Iterate to a fixed point. For each retained p insert D with support disjoint from A,B,C and repeat.

Two independent executions (C++ queue saturation and Python synchronous set saturation) agreed on all rows. The 82 p forms give 3 collinear, 60 incompatible supports, 16 oversized closures and three survivors 41,49,81. Their 408 q forms give 9 collinear, 174 incompatible supports, 36 prescribed-line or cap conflicts, 152 oversized or overlarge translation intersections, and 37 survivors. A third replay also checks every support coset (at most three points, triple must be the unique long orbit on the support), with unchanged output.

```
41 81 15
49 81 15
81 85 16
81 89 16
81 95 16
81 96 17
81 102 16
81 106 16
81 110 16
81 113 16
81 115 16
81 117 16
81 122 16
81 125 16
81 127 16
81 129 16
81 130 16
81 132 16
81 136 17
81 140 16
81 146 16
81 147 16
81 153 16
81 157 16
81 163 15
81 165 15
81 171 15
81 174 15
81 187 16
81 189 15
81 190 15
81 206 16
81 213 16
81 221 16
81 227 16
81 238 16
81 243 16
```

The triples are (p,q,forced closure size), not completions. Next: extend each support to a fully assigned vector host, retaining the intersection and cap checks. Executed source and log SHA256 digests follow. No Lean acceptance or unrestricted root result.

```
cb5e299857f41f63c38f8351a0f95233eaf137d841f1c27f31eaea10a4886945  double.cpp
d47a8dadaa60b132fdd8af130543797d54a556c1bbe3f3175cf965c14d3e0fe4  double_replay.py
89f3f0b7a81553c34d1ca284686e3ee5e6707605420f6fd2404865279af399b6  double_strong.py
5bafecc623d5e84f114f80ac0ffe296105c1fba25b1a4c63d446425d41b29da5  double.log
348bae08050d386287aa8eb79b0d2ff3672ea9769dc1116d299c4c663feb7440  double_replay.log
348bae08050d386287aa8eb79b0d2ff3672ea9769dc1116d299c4c663feb7440  double_strong.log
```
