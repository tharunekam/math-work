# The carry history at an exact six-site total

Let A be an ordinary integer B₃ set. Choose six disjoint sets of n sites each inside any common interval of length Cn³. Assign each role an arbitrary sign. Write x for the signed sum of the first three sites, y for the signed sum of the last three, and t=x+y for the physical integer total. There are Ω_C(n³) different t with the following property.

* A single family of Ω_C(n) representations of t has **no site in common** between any two representations. In each representation all six sites are different.
* Fix in advance up to n^ε digit coordinate systems in total, in bases two and three, for some absolute ε>0. In every one of them the same family has **pairwise distinct complete carry words** when adding the recoded x and y. The unit multipliers and the two translations can be arbitrary and chosen after seeing all six sets. The families themselves can depend on t.

In base b the modulus is N=b^L chosen as the smallest power exceeding 12(C+1)n³. A coordinate system sends x to (r x+u) mod N and y to (r y+v) mod N, with the same unit r and unrelated integer offsets u,v. Thus the output digits at the physical total are those of (rt+u+v) mod N. Include the last carry bit in the word. Translating the whole site interval is harmless, since within each role the signs are fixed. These families exist in every sufficiently large prefix of a hypothesized cubic-cap counterexample: six prescribed disjoint rank blocks of n comparable ranks lie in such an interval. No distribution hypothesis on the sites is required.

## Information at a fixed total

Put
$$
 h_b=\frac1b\sum_{j=0}^{b-1} H_2(j/b),\qquad
 H_2(p)=-p\log p-(1-p)\log(1-p)
$$
with zero endpoint contributions and natural logarithms. For a fixed output z in [0,N), sample the first input uniformly there and take the other input to be z minus the first modulo N. Let Q_z be the resulting law of the carry word. If the current output digit is a and the incoming carry is c, the numbers of input digits giving outgoing bit zero and one are respectively a+1−c and b−(a+1−c). Thus Q_z(w) is exactly the product of the indicated transition counts divided by b^L.

When z is also uniform, its digits and those of the first input are independent uniforms at every column. The successive variables minus the logarithm of the realized transition probability are independent and identically distributed, despite the incoming carry. Indeed reflecting a→b−1−a and the two carry bits interchanges their multiplicities, so the conditional distribution of this information given the complete past is fixed. The variables lie in [0,log b] and their common mean is h_b: averaging the binary entropy over all output digits uses j=1,…,b for incoming zero and j=0,…,b−1 for incoming one. Both sums agree.

Consequently for fixed δ>0, outside O(N exp(−c_b δ²L)) output residues,
$$
 Q_z\{w:\ |{-}\log Q_z(w)-Lh_b|>\delta L\}
     \le 2\exp(-c_b\delta^2L).
$$
Apply Hoeffding's bound to the joint experiment and Markov's inequality in z, decreasing c_b to absorb the square root. Every remaining typical word has at most N exp(−L(h_b−δ)) possible first inputs. This assertion is uniform over all deletions of inputs.

There is a fixed-output entropy law too. If a subset of first inputs has at least κN elements, the uniform surviving input induces a word law P dominated by Q_z/κ. With tolerance L^(2/3), the same joint estimate excludes O(N exp(−c_b L^(1/3))) outputs and bounds the surviving atypical mass by O_κ(exp(−c_b L^(1/3))). From
$$
 H(P)=E_P[-\log Q_z(w)]-D(P\mid Q_z),\qquad 0\le D(P\mid Q_z)\le\log(1/\kappa),
$$
one obtains H(P)=Lh_b+O_(b,κ)(L^(2/3)). The estimate holds at each remaining output for **every** such subset. Conditioning on an arbitrary rich individual output such as 0, without excluding atypical outputs, need not give this entropy.

## Physical sums, matching, and the change between bases three and four

There are exactly n³ distinct x and n³ distinct y. Equality between two x-labels gives an equality of ordinary three-sums by moving all negative roles across. The disjoint role sets identify the site in each role, even when the original signs vary by role. The same applies to y. Their physical sum range has length at most 6Cn³, and each fiber has at most n³ records. Summing all n⁶ pairs therefore gives Ω_C(n³) totals with at least κ_C n³ records, for a fixed positive κ_C.

For each base, the maps t→(rt+u+v) mod N and x→(rx+u) mod N are injective on the respective physical ranges. Each chosen coordinate system removes at most O(N exp(−c_b δ²L)) bad totals. At every remaining rich total it discards at most O(N exp(−c_b δ²L)) records as atypical, independently of any site degrees. What matters for the subsequent greedy selection is
$$
 h_2/\log 2=1/2,\qquad h_3/\log3=2 H_2(1/3)/(3\log3)>1/3.
$$
The ternary strict inequality is equivalent to 27>16. Fix δ small enough that h_b−δ>(log b)/3 in both bases. Choose a sufficiently small absolute ε>0, so that even multiplying the two exceptional bounds by n^ε leaves o(n³), and multiplying the typical per-word bound by n^ε leaves o(n²). This choice is possible since N is comparable to n³ for fixed C.

Greedily select a surviving record. For a fixed physical total, each site belongs to at most n² records: choose the two partners in its half and the opposite half is determined. Erase the at most 6n² records incident to the chosen sites. Also erase every record with the same word in any specified coordinate system. Their combined number is o(n²) by the typical-word bound. Starting with Ω_C(n³) surviving records gives Ω_C(n) selections simultaneously satisfying all conditions. The argument tolerates subsequent deletion of any sufficiently small fixed fraction of the rich fiber, even independently at each t.

For every fixed base the single-output entropy statement still holds. At b=4, h_b/log b is already below 1/3. For a fixed typical output the total number of typical words is at most exp(L(h_b+δ)). Thus the same typical-word argument cannot deliver a linear-size site matching with distinct quaternary words. This does not bound the number of rare carry words one might use.

[FixedTotalCarries.lean](FixedTotalCarries.lean) verifies both one-column input criteria and the reflection of transition sizes, as well as the column digit sum under carry changes. The [native receipt](receipts/FixedTotalCarries.verified.json) covers these algebraic statements. The concentration, entropy, and integer matching deductions are written proofs above. The [regression](checks/check_fixed_total_carries.py) exhausts the complete conditional word probabilities and joint information-vector independence in four radices. It also checks the site-degree and word multiplicity bounds on true, signed, six-site fibers in a 47-site integer B₃ row, with four simultaneous binary and ternary coordinate systems. [Finite results](receipts/fixed-total-carry-checks.json).
