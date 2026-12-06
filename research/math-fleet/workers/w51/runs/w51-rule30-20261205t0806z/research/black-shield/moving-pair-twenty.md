# Twenty-cell reset potential

The earlier eighteen-cell potential has a tight six-edge cycle. Retaining two more eastern cells rules out every tight cycle of that potential. The width-twenty tight graph has 35,136 high-delay states and 56,261 internal tight edges. The longest tight continuation, including the terminal high-delay step, has thirteen edges.

Write \(V_{18}\) for the earlier potential and \(h\) for the maximum remaining tight-path length. The construction nominates \(11V_{18}+h\), then takes its integer quotient by three. The result \(V_{20}\) has range zero through eighteen and satisfies

\[
 11d+V_{20}(\text{next})\le 95+V_{20}(\text{current}).
\]

The upper coefficient per pair is \(95/11\), strictly below \(26/3\). This improvement is compatible with the earlier abstract sharpness theorem because the latter quantifies over potentials of eighteen retained bits.

The graph construction enumerated 52,953,088 transitions. Independent unbounded integer recurrence replay checked every one of 167,772,160 exterior completions for the 106,496 words with delay eight or nine. For delays through seven, the potential bound gives \(11\cdot7+18=95\). Every one of the 1,048,576 values was decoded from the reduced 2,805-node decision diagram.

These statements currently have numerical verification. The new physical lift requires a thirty-one-cell sample. The complete concrete finite inequality and its physical transfer await Lean verification. The canonical singleton center nonperiodicity theorem remains open.

The reproducible script takes the earlier eighteen-cell potential receipt and the exact seven-bit delay source as its two arguments.
