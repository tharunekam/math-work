# The first five jumps for finite Rule 30 seeds

Normalize the leftmost black cell of a nonempty finite seed to offset zero. The first four increases in the eventual joint period occur at offsets 3, 8, 29 and 400. The following list gives the complete set of offsets where that period first becomes 32, according to the independently replayable exhaustive computation.

    87867, 183184, 196189, 229338, 253537, 271596, 291257, 527724,
    551910, 555813, 575211, 634886, 645655, 667052, 770532, 894235

For the singleton seed the first value, 87867, was documented by Stephen Wolfram. G. P. J. W. Quint has also documented individual alternative branches. Eric Rowland gives the general diagonal-period growth law in “Local Nested Structure in Rule 30,” §5. These numerical findings do not establish an asymptotic bound on the center density.

* https://www.wolframscience.com/nks/notes-2-1--rule-30/
* https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf
* https://www.rule30prize.org/

## Exhaustion and realizability

In the frame moving with the left edge, set z_i(t)=x_t(i−t). On a joint clock of m=2p phases, a temporal column is an m-bit word and T shifts it forward one time step cyclically. Three consecutive words obey Tc=a xor (b or c). At a doubling the previous column is identically zero, its predecessor has odd weight over p steps, and the new column is complemented after p phases. This follows by composing the single-bit update c(t+1)=a(t) xor (b(t) or c(t)): a nonzero b resets c in each cycle, while b=0 copies c with a possible toggle. The new word modulo cyclic rotation has just 1,1,2,16 candidates at incoming periods p=1,2,4,8. No phase information is discarded across adjacent words, since a simultaneous temporal rotation commutes with every update and preserves the constant boundary.

The induction begins at the normalized left boundary. The first column is permanently one, column 1 becomes one, column 2 then becomes zero, and column 3 eventually toggles at every step. Thus the first increase is forced for every finite seed.

The inverse spatial map H(a,b)=(Tb xor (a or b),a) is deterministic. Every genuine new-period pair (0,y) must reach the virtual boundary pair (0,all-ones) after exactly its spatial offset. Test all rotation classes by running each backwards until the first repeated ordered pair. The only anchored classes are (y,j)=(1,3),(3,8),(45,29),(1275,400). Once the virtual boundary pair is reached the predecessor is (0,0), which is fixed.

Starting with each anchored class, extend the complete periodic prefix one column at a time. A nonzero middle word has exactly one cyclic successor, obtained by reset and checked by substitution. A zero middle word with even preceding weight has two complementary successors, and a zero middle word with odd preceding weight has none on this clock and forces the next doubling. The stored counts are actual complete traversals without budget exhaustion. On the 16-phase clock the rooted traversal visits 2158626 pair occurrences, encounters 15 bifurcations, and stops at 16 leaves.

There is an independent existence check for each listed leaf. For a terminal offset q and odd 16-bit word w put z_(q−2)=w, z_(q−1)=0; reconstruct all earlier words by H. Check the virtual boundary and all q×16 local equations directly and read the first four doublings from the recovered periods. Turn this witness into a finite seed by setting z_i(0) from these words for 0≤i<q and zero elsewhere. The autonomous dependence on columns to the left proves that the displayed prefix persists from time zero, and odd parity forces the next column to double. The JSON records the driver, seed population and number of local equations checked for each witness.

Run `node anchored-jumps.mjs` and compare its stdout with `anchored-results.json`. Every result in this file has computational and elementary recurrence justification. A Lean certificate of this complete enumeration remains open.
