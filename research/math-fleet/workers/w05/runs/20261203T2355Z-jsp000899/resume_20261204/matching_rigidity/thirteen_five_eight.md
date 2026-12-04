# Two diameter components cannot have sizes five and eight

An eighteen-site planar set with no three collinear, eight positive distances and exactly thirteen diameter endpoints cannot have two nonisolated diameter components of sizes five and eight. The [previous partitions](thirteen_four_nine.md) leave 176 candidate hull graphs. The present exclusion removes all 22 graphs of this partition, leaving 154: twenty-three of sizes six and seven, and $84,38,8,1$ with three, four, five, six components. This remains a restricted thirteen-endpoint theorem.

The [model for two-component forests](thirteen_large_pair.md) gives [181 candidate words](thirteen_five_eight_ranks.txt) from the frozen C++ generator on input partition `5,8`. It assigns each true positive subangle one of at most three increasing labels. The [verifier](thirteen_five_eight.py) first tests whether the eight-site component is a path, all six interior apex labels agree, and its six turns all have the same cyclic orientation. The [eight-site path theorem](eight_diameter_arc.md) then excludes the word. Of the remaining words four use three labels $\alpha<\beta<\gamma$. In each, an arc with exactly two incident subangles of label one has its span forced to rank three. The three distinct observed side labels must be ranks one, two and three, since every true side in these ternary words has these ranks in the enumeration. Its two-edge span therefore forces $\gamma=2\alpha$ by strict increase of the chord function for these angles. Substitute this sum in each internal cosine exponent. All further cases now have at most two variables.

The unary gcd and binary factor/resultant tests use the [four-plus-nine](thirteen_four_nine.md) parameter ranges without change: nine positive true subangles sum to less than $\pi$, hence the half-tangent of the smallest observed angle is in $(0,1/5)$; all individual half-tangents are in $(0,3/5)$. With one actual angle the input generator may name it with a higher side-rank label; the component coordinate reconstruction compresses the observed values in increasing order. Squared chord cosine expressions remain valid within each component. Global rank representatives and pigeonhole disjunctions use only equalities of squared lengths. All denominators introduced by angular substitution are powers of the strictly positive $1+x^2$, $1+y^2$.

## A mixed four-site test

Let $u_0,u_1,u_2,u_3$ include vertices from both components. Order their six squared lengths as $A,B,C,D,E,F$ on pairs $01,02,03,12,13,23$. For $U=A+B-D$, $V=A+C-E$, $W=B+C-F$, twice the Gram matrix of $u_1-u_0,u_2-u_0,u_3-u_0$ is
\[
 \begin{pmatrix}2A&U&V\\U&2B&W\\V&W&2C\end{pmatrix}.
\]
Its determinant is zero in the plane, giving
\[
  8ABC+2UVW-2AW^2-2BV^2-2CU^2=0.
\]
For a chord internal to a component use its known cosine expression. For any global rank for which such an internal representative is known, every chord of that rank has the same squared length. The rank interval for expressions that agree identically may be intersected over all occurrences before choosing a representative. A mixed chord whose entire allowed rank interval has known representatives thus has a finite list of alternatives. For a quartet one may in general only require that **at least one** of the determinants from the Cartesian product vanish. A test that required all alternatives to vanish would be invalid. The present proof uses only products with exactly one choice, so each quartet yields one necessary scalar equality and each surviving word needs only one mixed quartet. A chord with an unavailable global representative never enters the chosen determinant. None of the mixed lengths are computed by subtracting coordinates in the two unrelated local frames.

The [determinant implementation](thirteen_cross_gram.py) rewrites each nonconstant cosine monomial from the local expressions into two conjugate Laurent monomials, with half its coefficient at each. These coefficients are even before division. It expands the integer determinant and collects reverse exponent pairs to return the same cosine format. The unary or binary projection then includes this additional singleton equation. The [complete output](thirteen_five_eight.txt) lists its quartet and actual hull/word for each of the six cases. There are 44 eight-site circular paths, 129 contradictions from the fixed-rank equations, two after adding rank-pigeonhole disjunctions, and six after adding one mixed quartet. All four ternary reductions have type $\gamma=2\alpha$. No real-fiber boxes or freely assigned component placements were used.

From the source directory the complete replay is
```sh
c++ -std=c++17 -O2 thirteen_tree_ranks.cpp -o /tmp/w05-five-eight-ranks
python -B thirteen_multi_input.py 5,8 | /tmp/w05-five-eight-ranks | cmp - thirteen_five_eight_ranks.txt
python -B thirteen_five_eight.py | cmp - thirteen_five_eight.txt
```
