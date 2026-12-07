# Consecutive eligible Fibonacci shifts

Let S consist of the integers F_s + F_t² for s,t ≥ 2 with F_s or F_t odd. The complete finite-state calculation gives the following classification.

| Length | Possible starting integers x for [x,x+length−1] ⊆ S |
| --- | --- |
| 4 | 2, 3, 4, and F_k² for k ≥ 4 with 3 ∤ k |
| 5 | 2 and 3 |
| 6 | 2 |
| 7 or more | none |

Consequently a single prime can account for at most six consecutive A154258 inputs, and the unique six-input block for a prescribed odd prime p is p+2 through p+7. Outside these small offsets, all four-input blocks sharing a prime begin at p+F_k² with F_k odd. This classifies blocks with a common prime. The registered conjecture allows a different prime at each integer.

## Arithmetic and representation

Fibonacci numbers have F_0=0 and F_1=1. The identity
`5F_t² = F_(2t−1) + F_(2t+1) − 2(−1)^t`
follows from Cassini and the odd doubling formula. A natural input x admits a finite binary expansion in columns F_2,F_3,… because F_2=1 and each next denomination is at most one plus the sum of all smaller denominations. Uniqueness and restrictions on adjacent digits are unnecessary. The binary strings representing values 0,1,2,3,4, after removing leading zeroes, are respectively the empty string, 1, 10, either 11 or 100, and 101. Every other such word has value at least 5.

For any fixed x, start at a column N divisible by 12 and read down to column 2, padding the binary representation on the left with zeros. When testing actual witnesses one may choose N above the linear index s and the upper square marker 2t+1 of every witness needed for x,…,x+6 and for the bare square test. There are only finitely many tested properties, so one N suffices. This padding matters because 2t+1 may exceed the highest nonzero column of x.

## Finite carry calculation

A linear mark subtracts 5 in one column s. A square mark subtracts 1 in each of columns 2t+1 and 2t−1. These two marks are separated by one untouched square column. The linear mark may coincide with either square mark. The high column residue modulo 12 determines t modulo 6, hence both the endpoint sign and whether F_t is odd. A completed square mark at the end forces t ≥ 2. The linear index is also at least 2. The Fibonacci recurrence modulo 2 gives F_n even exactly when 3 divides n.

Before processing column i the processed sum equals uF_(i+1)+vF_i. For binary input digit d and subtracted mark weights 5a+b, put e=5d−5a−b. The next carry is (u+v+e,u), with −6 ≤ e ≤ 5. After the last column both remaining Fibonacci weights are 1. A completed eligible marked path then identifies x+j as a member of S exactly when u+v+2(−1)^t=−5j. A completed square with no linear mark, 3 ∤ t, and endpoint zero tests the bare square simultaneously. Each offset has its own nondeterministic witness.

Both coordinates ≥17, or both ≤−17, form absorbing regions. At the endpoint their sum plus the sign correction has absolute value at least 32. Thus no path reaching these regions can certify j∈{0,…,6} or the bare square. The program discards them and has no other carry cutoff.

The queue begins with the singleton zero carry at column residue 0. Every reachable set of marked paths is visited on both input digits, including empty sets. At column residue 1 the input has just ended at column 2. Each observed ending checks all four equivalences in the table. Closure of the queue establishes the result for arbitrary finite input lengths. The completed Python search has 9,626 states, 19,252 directed transitions and largest subset size 36. A separately implemented integer-packed JavaScript search found the same 9,614 nonempty states and 19,228 transitions from those states. Terminal-state counts describe machine states rather than counts of integers.

The positive infinite family also has short explicit witnesses. For k ≥ 5, F_k²=F_(2k−2)+F_(k−2)² by the odd-index addition formula. The same equality for k=4 is 9=8+1. Its two indices cannot both be multiples of three. For the following three shifts use F_2,F_3,F_4=1,2,3 with squared index k. When 3 ∤ k all three are eligible. The finite run 2,…,7 has shifts 1+1², 2+1², 3+1², 1+2², 5+1² and 3+2².

## Verification scope

`python check_clusters.py` reruns the complete finite transition and endpoint check from an empty cache. The mathematical interpretation and carry derivation above are explicit. The full graph and its translation to the upstream A154258 predicate are pending Lean certification in this checkpoint.
