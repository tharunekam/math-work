# A signed four-square descent can lose the two smooth coordinates

The all-odd representation

$$
4\cdot 53=9^2+5^2+5^2+9^2
$$

is admissible. Its first root is $3^2$ and its second is $5$. Consider applying a four-by-four Hadamard matrix with entries $\pm1$ and dividing the transformed roots by four. This operation preserves the sum-of-squares identity at scale $53$ whenever all four outputs are integers. Permutations and sign changes of the inputs and outputs are allowed.

All four inputs are $1\pmod4$. An integral output therefore comes from a row with an even number of negative signs. Up to overall negation there are exactly four such sign patterns: the all-plus row and the three ways to split four positions into two pairs. Distinct orthogonal rows cannot be equal up to an overall sign, so any integral Hadamard transform uses all four classes. Its absolute output multiset is consequently

$$
\left\{\frac{9+9+5+5}{4},
\frac{|9+9-5-5|}{4},
\frac{|9+5-9-5|}{4},
\frac{|9+5-9-5|}{4}\right\}=\{7,2,0,0\}.
$$

The two restricted roots must both be positive, and $7$ is divisible by a prime outside both allowed supports. Only one output position can supply a restricted root. Thus this descent can fail even when the primitive value exceeds $1$ and every sign choice and permutation is tried. The primitive value itself has the independent admissible representation $53=1^2+4^2+0^2+6^2$.

This example also covers every linear transform of the form $v\mapsto Mv/4$ with an integral four-by-four matrix satisfying $M^\mathsf{T} M=4I$. Each column has squared length four, so its nonzero entries consist of either one $\pm2$ or four $\pm1$. If one column contains a $\pm2$, orthogonality forces all other columns to vanish in its occupied row. None can then contain four $\pm1$, so the whole matrix is twice a signed permutation. This gives half-integer outputs on this all-odd input. In the remaining case the whole matrix is Hadamard, already exhausted above. Even allowing the matrix to depend on the witness does not rescue this class of one-step recursions.

The unrestricted existence of a representation at each primitive integer remains the full conjecture's open part.
