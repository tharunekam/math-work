# Width of exact long-run strip certificates

For a shield of length $r$ and a finite tail $u$, the candidate theorem reduces existence of any positive-width certificate in the sponsor's `tailOK` language to the single test at width $\max(1,r+|u|)$. An accepted tail at a positive width remains accepted at every larger width. A finite family whose tails are individually accepted can use any common positive width covering all of its horizons.

The first proof projects each wide strip to its low bits. The next interior bit of the wide strip supplies the exterior bit permitted by the narrow update. The converse comparison starts with matching prefixes of the two strips. Each tick consumes one matching bit from the right. A tail of length $n$ only inspects its first column at times strictly before $r+n$, so the two observers agree once both widths cover that horizon.

The construction uses the original bitmask updates, image lemmas and `tailOK` predicate from the sponsor source pinned in the manifest. Katip Kurtuluş and the collaborators credited in `Rule30LongRunTails` supplied the long-run language. The source here adds the two width comparisons and the reduction to one test.

Run `node audit-width.mjs` for the independent scalar checks and five strict adjacent-width examples at shield length nine. The tests enumerate both exterior choices for every strip state through width nine. The four Lean declarations are awaiting the pinned checker. The singleton nonperiodicity problem remains open.
