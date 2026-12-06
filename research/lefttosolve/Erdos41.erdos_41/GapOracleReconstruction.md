# Reconstructing B₃ sets from a gap oracle

For an infinite ordinary B₃ row A⊆ℕ, let D be its set of positive differences. Three results hold.

1. Existence of such a row with prescribed D is first-order expressible in (ℕ,+,D). Its translate with least element zero is uniformly first-order definable in that structure.
2. In any fixed radix b≥2, A is b-automatic exactly when D is. Given an automaton for D one can decide existence and produce the normalized row's automaton when it exists. In the infinite realizable case there is a positive rational c with A(H)=c log_b H+O(1) and D(H)=(c²/2)(log_b H)²+O(log H). If the gap indicator is morphic, A(H)=O(H^(1/4)).
3. Over general computable oracles, the complete Turing-degree spectrum of (A,D) consists of the pairs (a,b) for which b≥a and b contains a set computably enumerable relative to a. This already holds with A(H)=Θ(log H) and D(H)=Θ((log H)²). In particular an ordinary computable B₃ row can have a gap set of any specified c.e. degree, including the halting degree.

## Additive first-order inversion

Normalize an infinite row to least element 0, and let q be its first positive vertex. The high two-anchor law in InfiniteGapReconstruction.md gives the exact expression

$$
A_q(x)\quad\longleftrightarrow\quad
x=0\ \lor\ x=q\ \lor\ (x>q\ \land\ D(x)\ \land\ D(x-q)).
$$

If x>q the alternative reflection q−x lies below zero. For 0<x<q membership is excluded by the choice of q. Express x−q with an addition equation. Define the first-order sentence Good(q) to say that q>0, A_q is unbounded, any two triples in A_q with equal sum agree under a permutation, and

$$
\forall d\,[D(d)\leftrightarrow(d>0\land\exists y\,(A_q(y)\land A_q(y+d)))].
$$

The six possible permutations form a fixed finite disjunction. Existence is exactly ∃q Good(q). When it holds the canonical row has membership ∃q(Good(q)∧A_q(x)): every good q produces a genuine normalized infinite row with those gaps, and uniqueness follows from exact gap reconstruction (two one-sided infinite rows with the same gaps are translates). This first-order elimination uses no quantification over sets.

With any three fixed distinct anchors a,b,c of a given row, one obtains a two-sided formula with no endpoint convention: add the three anchors themselves to the set of x for which all of |x−a|, |x−b|, |x−c| are positive gaps. The three-anchor lemma excludes every outsider. Thus, nonuniformly in the constants of a particular row, its characteristic function is truth-table reducible to the gap predicate via at most three nonadaptive queries. For a one-sided row the normalized formula uses at most two. Ordinary translations require only a fixed integer parameter.

## Automatic and morphic inputs

For a b-automatic predicate D, addition and equality of padded radix-b strings are automatic relations. Boolean operations and projected existential quantifiers implement every first-order formula effectively. Applying this to Good and canonical membership gives both the decision and synthesis algorithms. Conversely D(d) is directly first-order definable from A as d>0 and ∃y(A(y)∧A(y+d)). Thus automaticity in each fixed base is equivalent in the two representations. See Khoussainov and Minnes, *Three lectures on automatic structures*, §1.6, https://pi.math.cornell.edu/~minnes/LCsurvey.pdf .

By ContextFreeSidonGrowth.md the automatic row is a finite union of constant exceptions and affine geometric progressions with ratios powers of b and rational coefficients. Split the progressions into residue classes in the exponent to obtain a common ratio R=b^L. Reindex and discard finite initial segments so their positive leading coefficients in C+D R^k lie in [1,R). Two distinct surviving rays cannot have the same leading coefficient: equal constants give duplicate rays, while different constants would realize the same nonzero difference infinitely often, violating Sidon. If there are t surviving rays, the vertex count is (t/L) log_b H+O(1). The ordered rays are uniformly lacunary eventually, since consecutive ratios tend to one of finitely many numbers greater than 1, including across the period boundary. Consequently every positive difference ≤H comes from a pair with larger endpoint ≤K H for a fixed K, up to finitely many endpoints. There are O(1) vertices in (H,KH]. Since all positive differences are unique, D(H)=binom(A(H),2)+O(A(H)), giving the stated expansion. Here A(H),D(H) denote counts in [0,H].

For a morphic gap indicator the formula for A_q reads a fixed finite window of that indicator, apart from the prescribed initial q+1 outputs. A deterministic finite-state transducer retains the previous q bits and handles that finite initial segment. Morphic sequences are closed under finite-state transduction (Allouche and Shallit, *Automatic Sequences*, §7.9, https://www.cambridge.org/core/books/automatic-sequences/AA9B4FFC48F4CB4B03D6D9F90D5D8AFF ). The result of MorphicFactorComplexity.md applied to the decoded row gives the fourth-root bound. These recognition restrictions establish the desired zero lower cubic density on the corresponding subclasses.

## Exact Turing-degree spectrum on genuine rows

Necessity follows because D is c.e. in A by enumerating pairs, and two fixed anchors give A≤_tt D. For sufficiency choose an arbitrary oracle X and a set Y c.e. in X. We construct A of degree deg X and D of degree deg(X⊕Y). This realizes every pair in the statement by choosing Y of degree b and X of degree a.

Use stage bases B_i=32^(2i+4), with i≥0, and label s_j=32^(2j+1) for each j≥0. At the even stage i=2l include precisely B_i+1_X(l). At odd stage i include B_i. Arrange a computable-in-X schedule using the c.e. enumeration of Y so that each j∈Y is released once at an odd stage i≥j, at most one per stage: dovetail the enumerator and release the least eligible unserved j. At each such release also include B_i+s_j. At no other stage include a second point.

To verify B₃, compare two triples as signed radix-32 expressions. Even exponents 2i+4 determine the number of summands from every stage. Each odd exponent 2j+1 is assigned to a single released label, so its coefficient determines the number of high endpoints from that stage. Each singleton stage needs only its total occurrence count. All coefficients, including the constant, have magnitude ≤3, so successive reduction modulo 32 makes coefficient matching exact. The two triples agree as multisets, including multiplicities.

Given X, membership in A is decidable: the integer bound of a query bounds the possible base stages, and their fixed finite scheduling prefixes are computable in X. Conversely l∈X iff B_(2l)+1∈A. Likewise j∈Y iff s_j∈D. For cross-stage differences the distinct even-exponent coordinates forbid equality to any s_j, and for same-stage differences the labels are unique. Thus Y≤_m D. The anchor reduction gives X≤_T D as well.

For D≤_T X⊕Y, a difference involving distinct stages has larger base B_i<2d when it equals a query d. This follows since the smaller endpoint is at most (1+1/32)B_(i−1), while new endpoints are at least B_i=32²B_(i−1). All such pairs are fully decidable from a bounded prefix with X. The only remaining possibilities are d=s_j with j∈Y, decidable from Y. This proves the exact degrees. Each stage has one or two vertices, hence A(H)=Θ(log H). Internal labels in [1,H] number O(log H), and all cross-stage gaps come from sites of size ≤3H. Conversely all binom(A(H),2) internal prefix distances are distinct, proving the quadratic-logarithmic order for D.

This is an oracle-level classification for ordinary B₃ rows. The unrestricted positive-liminf cubic question remains open.
