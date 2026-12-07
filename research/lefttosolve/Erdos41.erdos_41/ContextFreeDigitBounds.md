# Digit grammars for ordinary B₃ sets

Let k≥2, and read positive integers in base k, most significant digit first with no leading zeros. Fix a digit horizon J. Write A for the represented positive integers with at most J digits. Suppose every positive difference occurs in at most g ordered pairs of A, with g≥1. This holds with g=1 for any ordinary B₃ set, since one can pad a two-sum equality by the same element on both sides. If a−b=c−d>0, the Sidon property applied to a+d=c+b forces a=c and b=d.

## Finite theorem for context-free grammars

Suppose a grammar in Chomsky normal form generates canonical numerals, with P binary productions and Q terminal productions. Then

    |A| ≤ J + g [P binom(J+1,3) + QJ].

The grammar may be ambiguous and may depend on J. Only the represented set through the digit horizon is required to have the difference bound. A recognizer with arbitrary behavior on noncanonical strings can first be intersected with the fixed finite automaton for canonical numerals. In Chomsky normal form this costs a constant factor in the number of productions, independently of J. An optional empty start production may be discarded here.

For a nonterminal X, let L(X,l) be its distinct terminal words of length l. Consider an occurrence of X deriving l digits in an accepted word, and write (u,v) for the strings before and after the occurrence. Fix X,l and b=|v|, allowing the prefix length to vary and the entire word to have any length ≤J. If L(X,l) has at least two members z,z', fix two in decreasing numerical order. Substitution in the same derivation context accepts both uzv and uz'v. Their positive difference is k^b(val(z)−val(z')), independently of the surrounding digits. The fixed completed word uzv determines v from its last b digits and u by removing the preceding l digits. Even at differing total lengths, canonical representations are injective. Thus all viable (u,v) number at most g.

For each length whose start language has at most one word, count that word directly. This costs at most J. For every other word choose any parse and a deepest occurrence X whose length-l language contains two distinct words. Such an occurrence exists at the root or below it. If its production is X→YZ, both child languages at their actual lengths t and h have unique words. For the fixed production, t,h,b, the interior is therefore determined and there are at most g exteriors. The number of triples t,h≥1, b≥0 with t+h+b≤J is binom(J+1,3). For a terminal production the interior digit is specified and there are J possibilities for b. Summing proves the bound. Different parses can only increase this upper count.

Every fixed context-free B₃ digit language therefore has |A∩[1,N]|=O((log N)³), and consequently satisfies Erdős 41 with an actual limit of zero. Moreover any family of such grammars recognizing the initial segments of a row with |A∩[1,N]|≥cN^(1/3) for every sufficiently large N needs Ω_{c,k}(N^(1/3)/(log N)³) Chomsky-normal-form productions to agree through N. Apply the finite theorem at the preceding complete digit horizon. The qualification on all sufficiently large N ensures the required count at that horizon.

## Deterministic finite automata

For a deterministic s-state automaton the number of represented words of each fixed length n≤J is at most (k+1)gs+k. In particular a fixed automaton gives O(log N) growth. For each state classify a nonempty canonical prefix p as small if at most g distinct canonical prefixes of length at most |p| reach that state, counting p itself. Each state has at most g small prefixes altogether. Any nonsmall prefix of length i reaches a state also reached by at least g other prefixes of lengths at most i. Two distinct accepted suffixes of any one length ≤J−i would yield the same positive difference for all g+1 distinct prefixes, impossible. Words having only small nonempty prefixes number at most gs, from their last prefixes. In every remaining word mark the first nonsmall prefix. It extends a small prefix or the empty prefix by one digit, for at most k(gs+1) choices. At exact total length n the suffix is then unique when it exists. This proves the assertion.

For a putative counterexample to Erdős 41, deterministic automata agreeing through N must have Ω_{c,k}(N^(1/3)) states. Indeed for a genuine B₃ row with m elements through x we have binom(m+2,3)≤3x, by counting the distinct triple sums, and therefore m≤(18x)^(1/3). Choose a fixed number d of digit layers such that (18 k^{-d})^(1/3)<c/4. For k^J≤N<k^(J+1), the row through k^J−1 has at least (c/2)k^(J/3) elements for all sufficiently large J. Delete the elements through k^(J−d)−1. Some single remaining length has Ω_{c,k}(N^(1/3)) elements and the finite automaton bound applies. The finite count through N imposes no condition on the automaton above N.

## A quadratic context-free example with distinct ordinary triple sums

Use base 256 and four nonzero digit values 1,4,16,64. For independent i,j≥0 form the canonical word

    1  0^(2i)  4  0^j  16  0^j  64  0^i

Here 16 and 64 denote one digit each. This is context-free: after the leading marker use an outer recursion wrapping two zeros on the left and one zero on the right, around the sublanguage 4 0^j 16 0^j 64. The four marker positions counted from the right are

    3i+2j+3,  i+2j+2,  i+j+1,  i.

The number of words of at most J digits is the number of pairs satisfying 3i+2j+4≤J, which is Θ(J²). The last marker recovers i, and the next recovers j. This language is therefore outside the finite-automaton bound.

Consider any sum of three of these integers with repetitions. At each position the four multiplicities lie in {0,1,2,3}. The base-4 digits of their weighted sum identify those multiplicities individually, and the weighted sum is ≤255, so there are no base-256 carries. A triple equality thus identifies the multiset of the three values of each of four separate linear forms, after removing the fixed offsets above. Their coefficient vectors (3,2),(1,2),(1,1),(1,0) are pairwise linearly independent. Take a point of the first parameter triple. Under each form, its value matches at least one of the three points in the other triple. By pigeonhole two forms match the same point. Independence makes those parameter points equal. Cancel that common site and repeat, including repeated points. The set is ordinary B₃.

The quadratic example leaves a gap to the cubic upper estimate. These theorems prove the required limit for specified digit languages and constrain finite recognition of a hypothetical counterexample. An unrestricted B₃ row need not possess a small grammar. The general conjecture remains open.

Context-free block substitution has a classical literature, including W. Ogden, R. J. Ross and K. Winklmann, “An interchange lemma for context-free languages,” SIAM J. Comput. 14 (1985), https://doi.org/10.1137/0214031. The quantitative argument above is given directly.