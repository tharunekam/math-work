# Sparse rational kernels of Shallit's shifted Hankel matrices

For every shift k≥0 and positive order n, each nonzero rational vector in the kernel of H(k,n) has at least four nonzero coordinates. This is a restriction on a possible counterexample to Shallit's question. Vectors with larger support remain unresolved.

## Reduction to a word overlap

Let the first and last nonzero column indices of a kernel vector differ by D. Restrict to these D+1 consecutive columns and the first D+1 rows. The new square matrix is H(k+first,D+1), with the same signed relation. When D≤23, exact fraction-free elimination gives nonzero determinants for all 3,869 distinct word factors at orders 1 through 24.

Suppose D≥24. Every word factor of length 12 contains all four values, so each column restricted to these D+1 rows achieves 1 and 4. A single positive-valued column cannot vanish. A two-column relation must make the two columns positive scalar multiples. Their equal maxima force equality. Matching over D+1 rows at distance D would give an overlap.

For three columns choose signs and reorder them so that aX=bY+cZ with a,b,c>0. At rows where X equals 1 or 4, the bounds 1≤Y,Z≤4 give respectively a≥b+c and a≤b+c. Thus a=b+c. If Y and Z differ anywhere, write b/a in lowest terms with positive denominator q. Since 0<b/a<1, q≥2. Also X−Z=(b/a)(Y−Z). Hence q divides every difference Y−Z, including a nonzero integer of absolute value at most 3. Thus q=2 or 3.

The central raw letter is determined by its residues in a radius-6 interval for q=2, and in a radius-2 interval for q=3. This forces Y=Z=X on the common interior of at least D+1−12 rows. The same equality holds throughout the rows if Y=Z everywhere. Two of the three column positions have separation e≤floor(D/2). Because D≥24, the interior has at least e+1 letters. It therefore gives w[h+j]=w[h+e+j] for 0≤j≤e and e>0. Both independent finite automata below exclude such an overlap.

## Complete finite languages

For a desired length s, begin with all length-s factors of the first substitution prefix long enough. Replace that set F by the union of the length-s factors of σ(u) for u in F. Every length-s window in the substituted prefix is covered by the image of an s-letter window in the original prefix, including at its edges. Consequently the algorithm successively finds exactly the languages of successive nested prefixes. Equality in one step proves closure forever. These prefixes exhaust the one-sided fixed word.

The complete radius-6 language comprises 84 words and 72 distinct residue signatures modulo 2. The radius-2 language comprises 28 words and 27 residue signatures modulo 3. The saved dictionaries give the unique raw center for each signature. The same language calculation supplies every small Hankel factor used in direct integer elimination.

## Carry automata for raw overlaps

The least-significant-bit machine reads arbitrary equal-width binary encodings of k,d. It projects out a choice of j of the same width. Its 192 elementary states are the two addition carries for k+j and k+d+j, the borrow for d−j, and two letters. Initially the carries and borrow vanish and the letters are any unequal ordered pair. For the next input bits, choose one bit of j, perform ordinary binary addition and subtraction, and reverse one morphism transition for each resulting output bit. A terminal state requires borrow zero and the two remaining letters to be the starting-state evaluations of the final carries. These carries are 0,1,2, whose letters are respectively 1,2,2. Thus acceptance means exactly that some j≤d has distinct values at k+j and k+d+j. Every j≤d fits the input width.

Nondeterministic states are represented by subsets. Each transition is monotone under inclusion. The saved table gives 7 subsets for prefixes whose d is zero and 189 for prefixes whose d is positive. The initial subset contains a listed subset. Every successor of every listed subset contains a listed subset of the next status. Every positive-d listed subset contains an accepting state. These three checks prove universal positive-period acceptance by induction on input width. They use 784 transition checks. The independent most-significant-bit machine guesses both sum bits forward, retains signed prefix residuals and compares j to d lexicographically. Two extra leading zero input columns leave room for the sums. Its serialized table satisfies the same forward induction with 5,324 transitions.

The signed checks with j prescribed compare the exact LSBF predicates against direct equality of the two literal iterated-word entries for all 32,768 triples k,d,j<32. Those diagnostics distinguish the comparison and addition predicates individually. The universal conclusion uses the finite invariant.

## Reproduction

Run `python -B lowbits.py`, `python -B overlap.py`, `python -B decoders.py`, `python -B small_spans.py`, and `python -B audit.py` in this directory. The scripts use the Python standard library. The receipts are exact computational evidence. Lean kernel verification of this sparse-support argument is a separate step.
