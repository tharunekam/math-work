# A strictly smaller eastern black-population coefficient

In every genuine Rule 30 orbit write B and A for the black counts at sites z and z+2 in the same finite interval. Then

**98 A ≤ 587 B + 685.**

The previous W383 module weighted/TwoStepBlack.lean established A≤6B+6. Its optimal leading coefficient remained undetermined. The present bound reduces that coefficient to 587/98 while retaining an explicit endpoint allowance. The proof concerns an arbitrary true orbit. It does not prove that the singleton has a particular limiting density.

## Integer slack

Use the strictly eastern six-bit state, least significant bit at z+1. Its budget P, indexed 0 through 63, is

```
4 1 6 1 2 0 6 3 6 2 4 5 2 0 2 4 4 3 3 1 2 0 2 4 4 4 6 3 6 0 2 2 4 1 5 1 2 0 4 5 4 2 4 3 4 0 2 2 4 3 3 1 2 0 2 4 2 4 6 3 6 0 2 2
```

For any window width w≥6, define f(s,b,e)=(((s<<1)|b) xor (s|(s>>1)|(e<<(w−1)))) mod 2^w, with black center input b and far exterior bit e. Define slack δ=6b+P(s mod64)−bit₁(s)−P(f(s,b,e) mod64). Verify nonnegativity on the 256 possibilities at w=6. For w>6 the restricted successor uses the actual formerly internal eastern bit. Summing over an interval yields A ≤ 6B+6−Σδ.

## Bounding black ticks while slack stays zero

At width 6 construct every zero-slack edge. Split into strongly connected components. A component containing no internal edge with b=1 carries zero black cost on every internal path. Otherwise lift all its states by one eastern bit, recompute the zero-slack graph induced by those lifts, and recursively bound its internal paths there. Every actual path confined to the old component lifts to this graph via the true additional eastern site. No compatibility between separately optimized segments is assumed.

The condensation graph is acyclic. Give each component its recursively certified internal budget u(C), and each outgoing edge its own black indicator b. In reverse topological order put D(C)=u(C)+max({0}∪{b+D(C′):C→C′}). Any finite path visits each component at most once, hence D(C) dominates the total number of black ticks from a starting state therein. The recursion reaches width 28 with no internal black-cost edges in any cyclic component. Across the unions of positive components at widths 6 through 28 the survivor counts are

```
25 38 61 85 125 163 220 312 399 515 728 802 1012 1286 1266 823 633 539 500 602 235 71 0
```

A separate implementation using Kosaraju’s algorithm reproduced all 23 counts. The attached recursive Tarjan program obtains a root maximum of 97. It handles the exits from different positive components separately, so the bound applies to finite paths including any acyclic transition.

If an arbitrary physical interval has m positive-slack ticks, deleting those edges leaves at most m+1 zero-slack stretches. Each stretch carries at most 97 black center ticks; the removed edges carry at most m. Therefore B≤98m+97≤98Σδ+97. Substitution gives the displayed result. This proof is a computational finite-graph certificate; a Lean refinement is tracked separately.
