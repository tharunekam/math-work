# Equality for all original weightings with at most two positive capacity values

On the registered thirteen-vertex Vega graph, every normalized weighting whose **positive vertex capacities take at most two distinct values** has a real half of unordered energy at most \(1/50\). Equality holds exactly when the positive support is a complete blow-up of a five-cycle and each of its five classes has total weight \(1/5\).

The earlier \(C_5\) and \(F_3\) arguments already classify equality for arbitrary real capacities on 8,072 of the 8,192 original supports. The new part covers **every two-valued weighting on each of the remaining 120 supports**, including the full thirteen-vertex graph. The proof gives a strict quantitative bound there. It also lifts through any of the six recorded template maps whenever the positive target class masses take at most two distinct values. Within a preimage class, the individual original capacities may vary arbitrarily.

## The 120 remaining supports

Take any nontrivial partition of one of these supports into \(A,B\), write \(a=|A|,\ b=|B|\), and give the two classes total masses \(1-t,t\). Thus the individual capacities are \((1-t)/a\) and \(t/b\). For \(0\le t\le1\), the minimum unordered half energy satisfies
\[
  m(w(t))\le\frac1{50}-\frac{\min(t,1-t)^2}{8800}.
\]
The bound is strict below \(1/50\) for \(0<t<1\). This includes the uniform ratio \(t=b/(a+b)\). At \(t=0,1\) the support has changed. The separate exact uniform-center calculation identifies all sharp endpoints as uniform induced five-cycles.

There are 98,952 unordered nontrivial two-block partitions on these 120 literal original supports. They reduce to 8,168 representatives on 17 induced isomorphism types, using only exact graph isomorphisms and exchanges of the two color names. The longest witness list for one partition has five intervals. Every knot is rational with reduced denominator at most 80.

| Affine witness intervals on a line | Number of partition representatives |
| ---: | ---: |
| 1 | 5,024 |
| 2 | 2,929 |
| 3 | 167 |
| 4 | 32 |
| 5 | 16 |

## Why the finite controls prove a real-variable result

For each segment \([l,r]\) the certificate gives an original box half \(x\) at \(l\) and \(y\) at \(r\). Each endpoint half fills an explicit set and uses at most one additional pivot. The independent checker rebuilds each of the thirteen coordinates from the two literal capacities and verifies its sign, capacity and total mass. For \(t=(1-u)l+ur\) take \(s=(1-u)x+uy\). It stays in the original box and has mass \(1/2\). With \(M\) the original symmetric adjacency matrix and \(E(z)=z^\top Mz/2\),
\[
 E(s)=(1-u)^2 E(x)+2u(1-u)\,x^\top M y/2+u^2 E(y).
\]
All three coefficients are at most \(1/50\). Each internal endpoint is strict. On every segment at least one of the three coefficients is strict. The smallest positive difference from \(1/50\) amongst all these coefficients is exactly \(\delta=1/8800\).

For a segment strictly inside the parameter interval, both endpoint differences are at least \(\delta\), giving a deficit at least \(\delta((1-u)^2+u^2)\ge\delta/2\). On a first segment ending at \(r<1\), its right endpoint contributes at least \(\delta(t/r)^2\ge\delta\min(t,1-t)^2\). The last segment has the reversed bound. If the entire unit interval uses just one segment, any positive endpoint difference contributes at least \(\delta\min(t,1-t)^2\), and a positive mixed difference contributes \(2\delta t(1-t)\). This proves the displayed bound with the same constant for all original partitions.

In particular, a nontrivial open neighborhood of every interior two-valued weighting on a residual support remains strict in the *entire* original simplex. If an arbitrary thirteen-vertex weighting has total-variation distance \(h\) from this two-valued \(w(t)\), the sufficient condition is
\[
  \eta(h)<\min(t,1-t)^2/8800,
\]
where \(\eta(h)=h(1/2-h)\) for \(0\le h\le1/4\) and \(\eta(h)=1/16\) afterwards. This follows from the triangle-free transfer inequality.

## Reproduction and scope

The verifier reads the original adjacency bytes and the frozen list of all 120 remaining supports. It checks the vertex bijections and both directions of every induced edge relation. It explicitly maps each of the 98,952 original partitions to a certified representative. It reconstructs 23,182 physical half vectors, 11,591 mixed energies and 6,846 strict internal endpoint occurrences in integer arithmetic. Each interval list covers exactly \([0,1]\), with every pair of consecutive rational endpoints compared by cross multiplication. The input contains full sets, pivot labels and interval endpoints, so the independent replay needs neither the witness search nor a numerical optimizer.

Run `node verify_two_value_segments.mjs` in this directory. The adjacent `two-value-verdict.json` contains the replay totals. The 8,072-support result is proved in `Andrasfai-strict-bound.md`; the 120-support list and lift are in `Six-positive-templates.md`. The weak bound and the equality criterion claimed here for the residual supports assume at most two positive vertex values, or a listed quotient with that property. The checked real-interval argument is independent of the pending Lean assembly of the full registered weighted theorem.
