# Exact lower bounds on descriptions by unions, sumsets and digit grammars

Let \(A\) be a finite set of nonnegative integers with unique unordered pair sums, repetitions allowed. Every nonempty \(B_3\) set has this property by padding both pairs with one common element. Even when a construction may reuse its intermediate finite sets, the following bound is sharp.

**Sumset circuit theorem.** A finite acyclic circuit starts with arbitrary singleton sets of integers. Each remaining gate takes the union or Minkowski sum of two previous sets. If its output is \(A\), it has at least \(|A|-1\) binary union gates. Singletons and Minkowski additions may be used freely. A list of the elements followed by binary unions attains equality.

**Proof.** A subset \(B\) with two distinct elements can be translated into \(A\) by at most one offset. Indeed, for \(u<v\) in \(B\) and distinct offsets \(s<t\), the two unordered pairs \(\{s+u,t+v\}\) and \(\{s+v,t+u\}\) have equal sums. The first pair contains the smaller point \(s+u\), so the pairs are different, including when the middle two values coincide. In particular a translate of a Minkowski sum of two nonsingletons cannot lie in \(A\). This uses exact integer equalities; carrying between digits never creates an exception.

For each nonempty gate value \(B\), use its least element as its reference point. Consider any \(x\in A\) other than the reference point at the output. Descend through the circuit maintaining \(x=t+y\), where \(y\) is a nonminimum element of the current gate and \(t+B\subseteq A\). At an addition gate one input is a singleton. Absorb its value in \(t\) and descend through the other input. At a union gate, descend through a child in which \(y\) is nonminimum if possible. Otherwise \(y\) is the larger of the two child minima: the smaller is the minimum of their union and is strictly less than \(y\). Assign \(x\) to this gate. Each descent moves to an earlier gate, and a singleton has no nonminimum elements, so an assignment occurs. The assigned gate is nonsingleton. Its translation into \(A\) is unique, and its two child minima are fixed. It can therefore be assigned only one value of \(x\), even when several paths reach it. This proves the bound for circuits with shared intermediate gates.

### An unconditional obstruction to context-free descriptions of cubic prefixes

Fix base \(b\ge2\), length \(d\), and a context-free grammar in binary Chomsky normal form with \(R\) binary productions and \(T\) terminal productions. Let \(P_d\) be the integers encoded by the accepted words of exactly \(d\) digits, allowing fixed-width leading zeros. If \(P_d\) has unique pair sums, then
\[
 |P_d|-1\le R\binom{d+1}{3}+Td .
\]
This also holds for a grammar chosen separately at each length, and imposes no conditions on its other accepted lengths.

For nonterminal \(X\) and positions \(0\le i<j\le d\), compute the set of contributions from all substrings derivable from \(X\) on \([i,j)\), weighting each digit at position \(k\) by \(b^{d-1-k}\). A terminal production gives a singleton. A production \(X\to YZ\) and split \(i<k<j\) gives the Minkowski sum of the two child sets. Take the union over matching productions and splits. Discard empty alternatives and unreachable cells. Nonempty cells of shorter lengths are available first. A cell with \(l\ge1\) live alternatives uses at most \(l-1\) binary unions. Summed over the chart, there are at most \(Td+R\binom{d+1}{3}\) alternatives. The output is exactly \(P_d\). Apply the circuit theorem.

Consequently an infinite \(B_3\) set whose usual base-\(b\) representations form a context-free language obeys \(A(N)=O_{A,b}((1+\log N)^3)\). Prefixing an arbitrary string of zeros preserves context-freeness, so one fixed grammar recognizes the padded representatives of every element up to the current height. In particular the Erdős 41 conclusion holds with an ordinary limit of zero throughout this class. In the opposite direction, a finite cubic-critical prefix of size at least \(cN^{1/3}\) requires \(R+T\gg_{b,c} N^{1/3}/(1+\log N)^3\) productions even when the grammar depends on the height and is only exact on that digit length.

The finite lower bound applies to every B₃ prefix without a regularity hypothesis. The root remains open because its hypotheses supply no small union–sumset circuit or context-free grammar for the membership relation. A short unrestricted program that enumerates a row need not furnish a small circuit in this model. The chart construction is the usual binary context-free parsing recurrence. No claim of historical priority is made.

### A linear bound for automata and a quadratic context-free example

For a finite automaton with E transitions, the length-d layered graph computes each accepted contribution set by shifting an earlier state set by one weighted digit and taking unions. Empty entry states can be dropped. Allowing a final union over accepting states gives at most Ed plus the number of final states binary unions. A fixed automaton for the padded representations of a Sidon set therefore gives O(log N) elements below N. The powers of four reach this order for a B₃ set, since three copies of any digit position never carry in base four.

The context-free class already contains a B₃ set with Θ((log N)²) elements. For i,j ≥ 0 take the base-four string

    1 0^(4i) 1 0^(8j) 1 0^(4j) 1 0^(4i).

A grammar is S → 1T, T → 0000T0000 | 1U1, U → 00000000U0000 | 1. The occupied positions, from right to left, are 4i, 4(i+j)+1, 4(i+3j)+2 and 4(2i+3j)+3. In a sum of three such numbers each digit is at most three. Sorting occupied positions by their residues modulo four thus gives the multisets of each of the four integer projections of the three input pairs, including multiplicities.

The four linear forms have pairwise independent coefficient vectors. Take any one input pair on the left of a triple-sum equality. Its projection agrees with that of some input on the right in each of four directions. Two of the directions must pick the same one of the three right inputs. Equality in these independent directions recovers that very pair. Remove one occurrence on both sides and repeat, proving uniqueness of every unordered triple. Different pairs encode different numbers by the same decoding. The largest occupied position is 8i+12j+3, so triangular lattice-point counting gives the claimed quadratic logarithmic order. This separates automatic and context-free descriptions among B₃ sets without deciding the cubic versus quadratic logarithmic gap.
