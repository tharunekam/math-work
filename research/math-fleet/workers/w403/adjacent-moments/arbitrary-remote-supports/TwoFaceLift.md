# Two terminal equations restrict the faces of a moving family

The [coupled binary lift](SevenImpossible.md) applies to any two terminal equations on the same pair of fixed bases. This imposes an additional condition on the directions of an unbounded family of equal ordinary and exceptional moments. In particular, a positive two-dimensional family cannot have just two generator lines, irrespective of all moving counts, fixed bases and offset sizes.

Use an integer parameter direction in a multivariate identity. Let \(k,j\) be the counts with positive projection on the ordinary and exceptional sides. Let \(l,h\) be the negative counts, and \(C,B\) the marks with zero projection. The extreme Laurent coefficients, after dividing out their dyadic powers, give
\[
 o(k!)W_{k+1}(C)=o((j+2)!)W_{j+3}(B),\qquad
 o(l!)W_{l+1}(C)=o((h+2)!)W_{h+3}(B).
\]
This also holds when one endpoint has both counts zero. All factorial multipliers displayed are odd. These formulas ignore the sizes of marks with nonzero projection because their weights are pure powers of two.

For an equation \(uW_a(C)=vW_b(B)\) with \(u,v\) odd, set \(s=\min(v_2(a),v_2(b))\). Given the binary masks below exponent \(e\ge1\), the bit at \(e+s\) gives an affine equation on the next two base bits, with coefficients over \(\mathbb F_2\)
\[
 (1,0)\text{ if }v_2(a)<v_2(b),\qquad (0,1)\text{ if }v_2(a)>v_2(b),\qquad (1,1)\text{ if equal}.
\]
Indeed inserting the mark \(2^e\) changes the moment by \(a2^eW_{a+1}\); the last factor is odd. Future bits do not contribute. Two distinct such rows are independent. Apart from the initial compatibility conditions they determine both entire fixed masks uniquely by induction. In particular two different finite positive base pairs cannot satisfy the same two equations if their rows differ.

Now suppose some mark with zero projection moves along a transverse direction in the original positive family. Translate the parameter integral distances along a direction in the relative interior of its positive cone. Some mark in \(C\) or \(B\) grows, and the fixed bases at the selected projection therefore vary. One may avoid the finitely many coincidences of exponents at sufficiently large integer translates; identical slopes with distinct offsets never collide. The same two terminal equations hold after each translation, with unchanged counts and odd multipliers. Hence
\[
 \operatorname{sign}\!\left(v_2(k+1)-v_2(j+3)\right)
 =
 \operatorname{sign}\!\left(v_2(l+1)-v_2(h+3)\right).
\]
The same statement holds for any signed family admitting two translates with different positive fixed-base pairs. Positivity of the recession cone supplies such translates in the applications here.

### Exposed faces and two positive directions

On every nonzero proper face of the cone cut out by nonnegative mark evaluations there is a formerly moving mark that vanishes. All evaluations on the face are nonnegative, so the opposite endpoint has \(l=h=0\). Its two orders 1 and 3 have the same valuation. Consequently \(v_2(k+1)=v_2(j+3)\) on every such face. By the [endpoint theorem](LogarithmicVelocityRank.md), the two integers are distinct and their smaller is a power of two. The larger must be an odd multiple of the smaller, at least three times its size. The [new positive-count bounds](FiveImpossible.md) put the smaller at least 16. In particular both positive mover counts on a proper face are odd.

Suppose a positive two-dimensional family has just two nonparallel generator lines. All generators on either line point the same way, because they evaluate positively in an interior direction. On each boundary ray precisely the generators of one line are positive, and the other line vanishes. Hence each of the two line groups has odd ordinary and odd exceptional count. In the interior the totals on both sides are even. Their terminal orders \(k+1,j+3\) are then odd and greater than one, contradicting the smaller-order power-of-two theorem.

This also excludes a positive family of rank \(r\ge2\) whose generator directions are all on \(r\) independent lines: project onto any two of them, leaving the others fixed. More generally it excludes any two-dimensional projection in which the nonzero projected directions have exactly two nonparallel lines and are strictly positive at a common parameter direction. The assertion is about actual polynomial families, and supplies no existence test for isolated numerical collisions of the registered adjacent-support problem. Target credit remains with @kamijyojapan, with the moment and triple precedents of @RoaringRagnar, @YizhiJiao and @jknollm.

[Binary lift and parity checks](verify-two-face.cjs) · [Results](two-face-check.json)
