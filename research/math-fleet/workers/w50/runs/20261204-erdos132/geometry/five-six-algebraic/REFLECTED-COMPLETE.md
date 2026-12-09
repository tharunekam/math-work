# Exhaustive reflected six-chord host

Let a Euclidean board determine at most eight distances and contain five distinct points on a circle, normalized to the unit phases $1,u,u^{-1},v,v^{-1}$. Suppose the five pins determine exactly six distances, no other point lies on their circle, and no line contains four board points. Then the board has at most sixteen points.

A point away from all chord bisectors sees five distinct pin distances, of which at least three are old. A point on an ordinary bisector sees four, of which at least two are old. In either case the ordered old spokes fix its coordinates. The exact-bisector lemma shows that specialization preserving all six chord labels preserves the recorded projection groups. The only remaining line is the common bisector of each inverse pair. It contains the pin 1, so it can accommodate at most two other board points, including the center if present. Thus seventeen points would require ten distinct observers determined by signed old spokes.

The signed norm bank has 2,640 record indices and 1,054 distinct admissible rational components. Its integral pin symmetries give 288 representatives. Each hypothetical board can be reparametrized onto one representative. If any other component vanishes there, the projection resultant and its attached record unions include the true first trace. If that representative is alone, it must carry ten record indices by itself. Five representatives meet this count. Across the five, all 44,762 selections of ten indices have nine generically different squared distances among the proposed points. A specialization with only eight distances forces one of the listed nonzero equalities, giving the remaining finite trace supports.

The combined list has 14,626 distinct irreducible first-trace polynomials. Real interval and fourteen static projective prime tables left 333; adaptive prime witnesses left 114. The staged computation issued 115 terminal certificates covering all 114, with one earlier certificate made redundant by a later prime. Seventeen certificates remove forbidden first-field factors before projective reduction. The other terminal checks covered 4,460 signed first/second trace embeddings. Of these, 3,824 were excluded by disjoint real distance enclosures, and 60 by exact nonzero-pin and distinct-chord identities. Each of the 576 remaining bindings had a single exact primitive field. There were 364 collapsed pin palettes and 212 admissible palettes. On the admissible palettes the maximum number of simultaneous calibrated observers attained by the exact search was six; ten were required. The proof permits arbitrary real phases and arbitrary positions for the other board points.

The exhaustive result is an ordinary, computer-assisted geometric theorem. The independent stock Lean receipt for formal axis preservation is in `chord-axis-stock.json`. The incidence, elimination, signed real interval, and number-field steps are checked by the supplied arithmetic programs.

## Reproduction

Use Node and Python with python-flint 0.9.0. From this directory, the complete assembly command is `node complete-host.js manifest-0.json`. The saved native result records the Node version, exact manifest and checker Git blobs, standard output, and exit status.

The following commands recompute underlying proofs from their numerical inputs. Each supports an optional half-open index range after the named stage, so separate proofs can be checked independently.

```sh
python replay-fields.py manifest-0.json factors
python replay-fields.py manifest-0.json pure
python replay-fields.py manifest-0.json mixed
node replay-primes.js manifest-0.json static
node replay-primes.js manifest-0.json adaptive
node replay-primes.js manifest-0.json qualifiers
python replay-fields.py manifest-0.json terminal
node complete-host.js manifest-0.json
```
