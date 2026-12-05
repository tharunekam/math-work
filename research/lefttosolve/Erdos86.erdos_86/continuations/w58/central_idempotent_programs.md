# Central idempotents in directional monoid programs

Let $M$ be a fixed finite monoid whose idempotents are central. In each direction of a square-free spanning subgraph of $Q_n$, consider a (dimension- and row-dependent) word of $M$-valued instructions on the other bits. Acceptance is an arbitrary Boolean function of the ordered product. Instruction repetition and word length are unrestricted.

**Theorem.** Suppose every maximal subgroup of $M$ is nilpotent. If each row uses polynomially many distinct instruction functions and their output-letter tests are polynomial-size, constant-depth unbounded-fan-in AND/OR circuits, the upper limiting edge density is at most $1/2$. The size exponents and depth bound are uniform. If each instruction instead reads at most a fixed number $r$ of bits, the number of rows of density above $1/2+\varepsilon$ is bounded in terms of $M,r,\varepsilon$, regardless of all word lengths.

This extends the nilpotent *group* theorem to monoids with transient elements and several group identities. Within the central-idempotent class it gives a dichotomy for unrestricted program length: a nonnilpotent subgroup already supports every Boolean row using one-bit instructions, by the established nonnilpotent group-program universality theorem. Consequently a half-density result for the entire latter program family would settle the unrestricted cube conjecture. The universality theorem and its references are in [the group-program note](group_program_rows.md). For broader context on finite monoid evaluation see [Beaudry, McKenzie, Péladeau and Thérien](https://doi.org/10.1137/S0097539793249530).

## The support of a product

Write $s(a)=a^\omega$ for the unique idempotent in the positive powers of $a$. A common exponent can be used since $M$ is finite. The central idempotents form a meet semilattice with $e\le f$ if $ef=e$. Denote the group of units of the local monoid $eMe$ by $H_e$; it is the maximal subgroup with identity $e$.

For any idempotent $e$, the element $ea$ is a unit in $eMe$ exactly when $e\le s(a)$. Indeed $(ea)^\omega=e s(a)$, and a power equal to the local identity gives an inverse. In a finite monoid a product is a unit exactly when both factors are units. For the nontrivial implication, a right inverse gives a surjective left multiplication map, necessarily bijective, so it also gives a left inverse. Centrality yields $(ex)(ey)=exy$. Applying these facts at every $e$ proves
$$
                    s(xy)=s(x)s(y).
$$

## Extracting a fixed number of group products

Fix one actual instruction word. Let $F$ be the set of elements of $M$ occurring at least $K=|M|$ times and put $f=\prod_{a\in F}s(a)$, with empty meet the monoid identity. Its full product $w$ satisfies $wf=w$.

In fact for any $a\in F$, consider the initial empty prefix and the prefixes ending immediately after the first $K$ occurrences of $a$. Two have equal values $p=pu$. The intervening nonempty subword $u$ contains $a$, so $s(u)\le s(a)$. From $p=ps(u)$ we obtain $ps(a)=p$. Centrality carries this equality through the entire remaining suffix of the word. Multiplication over $a\in F$ proves the claim.

Call a position rare when its letter belongs to $R=M\setminus F$. There are at most $C=|M|(|M|-1)$ rare positions. After projection by $f$, every frequent letter is in $H_f$. Because $wf=w$, it remains to recover the products of the at most $C+1$ intervals between successive rare positions in $H_f$ and the at most $C$ intervening projected single letters. The fixed final readout interleaves these factors in their original order. Empty intervals contribute the local identity.

## Number of input tests, independently of word length

Let $T$ be the number of distinct instruction functions in a row, including repeated occurrences only once. Fix a candidate rare subset $R\subseteq M$. An event that at least $k$ positions of a fixed prefix have their letter in $R$ is a disjunction over increasing $k$-tuples of positions of the conjunction of their membership tests. Only the tuple of instruction *types* matters to that conjunction, including when the same type occurs repeatedly. After deduplication it has at most $T^k$ terms. For fixed $k$, as the prefix grows the set of available tuples grows by inclusion, hence changes at most $T^k$ times. Thus across an arbitrarily long word there are only polynomially many distinct prefix predicates when $k$ is bounded. The same construction on the full word recognizes $F$ by $K$-fold tests for each individual letter.

For each fixed $R$ and each $0\le k\le C$, take a group register in $H_f$, with $f$ computed from the candidate $F=M\setminus R$. At position $j$, emit $fa_j$ into that register exactly when the category is correct, the letter is frequent, and exactly $k$ rare positions precede $j$. Otherwise emit its identity. For each rare rank $1\le k\le C$ and letter $a$, the event that $a$ occurs at that rank is the union over positions $j$ of the correct-category, rank, and letter tests. Across positions, the tuple of these fixed-arity predicate types has polynomially many distinct values by the preceding monotonicity argument. This disjunction remains polynomial size after deduplication. These flags, together with category flags, can be supplied by one-bit cyclic group registers receiving a single instruction each. An absent rare rank is recorded by the lack of any letter flag.

There are only finitely many registers, depending on $M$. Their direct product is a fixed nilpotent group. The compiled group program uses only polynomially many **distinct** polynomial-size AC⁰ queries, with constant depth overhead. The conditional instructions may repeat arbitrarily often. Apply [the Fourier restriction theorem for group queries](query_fourier_programs.md) and the [nilpotent group reduction](group_program_rows.md) to obtain the half-density conclusion.

For $r$-bit instructions, fix all coordinates outside any proposed growing set of individually high axes on a slice preserving at least their mean density. In dimension $h$ each remaining row now has at most $\sum_{j\le r}\binom hj |M|^{2^j}$ distinct possible local instructions, uniformly polynomial in $h$ for fixed $M,r$. Their letter tests have constant size. The preceding theorem rules out a sequence of such slices of unbounded dimension and density at least $1/2+\varepsilon$. This proves the high-axis bound without a length assumption.

The statement concerns the indicated representations of the rows. No restriction of this kind is known for unrestricted cube extremizers.

## Finite replay

The companion JavaScript checker uses an 18-element noncommutative monoid. Its first two layers carry dihedral labels, and saturation at layer two projects to reflection parity. Its maximal groups have orders eight and two. The checker verifies the multiplication laws, support criterion, frequent-letter recovery, and deduplicated prefix tests. Run `node central_idempotent_programs.js` and compare standard output with `central_idempotent_programs.json`.
