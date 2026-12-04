# The checked four-level negative case of Erdős 592

Write R(β) for OrdinalCardinalRamsey (ω^β) (ω^β) 3. The worker now proves
¬R(ω⁴) in every Lean universe. This is a negative case from the known
four-or-more-summand range, not an answer to the open three-summand
question. Here β is the exponent and the ordered graph has type ω^(ω⁴).

## The argument

1. Use four layers of finite words, ordered first by length and then
   lexicographically. The concrete carrier W4 has type ω^(ω⁴).
2. Give each word its own numerical vertex, independent of which other
   words are being considered. Its key is its outer length. Starting
   from this length, each raw leaf t advances the numerical coordinate
   by t+1. Each leaf has an intrinsic incoming tree height between 1
   and 4, encoded as 0 through 3.
3. Read all the leaves of two vertices in increasing coordinate order.
   The symmetric graph places an edge on the specified 13-run geometry.
   The finite-state invariant excludes a triangle on words of every
   finite length. It handles arbitrary fillers; it does not enumerate
   subsets or bound their order types.
4. Start with any full W4 subset S. Bounded shortlex freedom finds actual
   fixed-length words in S using two causal programs with seven and six
   controlled leaves. The second outer length can be chosen after the
   first fixed prefix. Executing the programs in alternation retains
   every raw leaf, including the final tails. The first run of each
   owner contains a dummy mark whose position is unrestricted.
5. Between successive retained marked leaves, the maximum physical
   incoming height is their separation height in the pruned tree. The
   complete scans are 4,4,2,3,4,3,2 and 4,4,1,1,1,1. Discarding the
   two leading scan entries gives the required five and four constraints.
   They force the automaton to accept the actual two vertices of S.
   Thus S always contains an edge. Pulling back this graph gives ¬R(ω⁴).
6. An additive principal β in the interval (ω³,ω⁵) can only be ω⁴.
   Every other countable β in this interval is negative by the already
   checked general pinning theorem. Together with the results strictly
   below ω³ this classifies all countable β<ω⁵ except β=ω³ itself.

| Entry point | What it proves |
|---|---|
| [W19FourCoreNegative.negative](lean/W19FourCoreNegative.lean) | The actual unconditional predicate at β=ω⁴ is false, without a countability premise on a separate variable. |
| [W19FourCoreNegative.pattern_arc](lean/W19FourCoreNegative.lean) | Any witnessed physical pair has an edge in the single specified graph. Useful for transfer to other carriers. |
| [W19RangeFive.iff_below_five_except_three](lean/W19RangeFive.lean) | For countable β<ω⁵, β≠ω³, R(β) iff β is 0,1,2,ω or ω². |
| [Four-core axiom audit](verification/W19FourCoreNegative/audit-summary.json) | Clean Lean 4.33.1 compilation; only propext, Classical.choice and Quot.sound in the final theorem. |
| [Range axiom audit](verification/W19RangeFive/audit-summary.json) | Exact conditional domain and native checked positive/negative prerequisites. |

The worker's original full answer and theorem in Target.lean remain open.
No official complete-target check, upstream submission, merge, or award
follows from this partial classification.
