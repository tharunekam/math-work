# Combining the marked ray with published right-edge records

A second implementation replayed all 33,554,432 phases of the 62-column physical right edge and obtained the same eight surviving phases as the independent temporal-column calculation. For K=30 they are the m values

0, 4, 6291460, 8388612, 16777216, 16777220, 23068676, 25165824

modulo 2^25. The upper density among positive n=2m is eight divided by 2^26, namely 2^−23. The direct comparison covers the finite startup m≤30.

Eric Rowland, *Local Nested Structure in Rule 30*, p. 4, reports the right-boundary record positions through exponent 40. The exact source is https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf (printed p. 4, first paragraph). The positions greater than 61 and odd in that published range are 63, 69, 77, 79, 91, 93, at exponents 25, 28, 32, 33, 39, 40 respectively. In his reflected coordinates a(r) is the first differing position after time 2^r. For the triangular orbit used here it is precisely the first additional column that breaks the common previous period 2^r. The six additional binary reductions in ODD-RECORDS.md therefore improve the upper density of all circumference-dependent first-wrap exceptions to 2^−29 (about 1.86×10^−9).

The bound through 62 columns is backed by two freshly run independent executable algorithms. The six subsequent record pins are credited published computational inputs. They were not recomputed to 2^40 in this run. They do not imply infinitely many odd records, zero error density or a solution of the singleton frequency prize.
