# Independent check of the H3 finite obstruction

The exact H3 assumptions and the negation of the two requested witnesses imply the generated CNF. The generator uses every triple when it encodes a monochromatic subset. The positive premise asserting the existence of five all-false points is unused. Every satisfying target counterexample would give a satisfying assignment, so the checked refutation rules out a mathematical counterexample.

## Reproduction

Run with standard Node from this directory.

```sh
node h3-exact-sat.mjs
node h3-exact-sat.mjs --dimacs > h3.cnf
node h3-exact-sat.mjs --lrat > h3.lrat
sha256sum h3.cnf h3.lrat
```

In the hosted JavaScript runtime, the generation, search, propagation-hint reconstruction and separate forward replay completed successfully. The last learned clause is empty. The CNF and LRAT byte counts include the final newlines. With a standard positive-hint LRAT checker, the two emitted files can also be verified independently of the included replay algorithm.

```json
{
  "variables": 742,
  "clauses": 35498,
  "counts": {
    "fixed": 8,
    "packet": 14560,
    "monochromatic": 12376,
    "joined": 8554
  },
  "conflicts": 18418,
  "learned": 18418,
  "inputUsed": 15896,
  "learnedUsed": 15585,
  "validated": true,
  "dimacs": {
    "bytes": 1198346,
    "sha256": "23e84e4a40112aeffdc9f32f6595fc59554f19a8cc235c74b1275e8ded0c5770"
  },
  "lrat": {
    "bytes": 4420903,
    "sha256": "964b1843381561e45d9c0819c7fbceb4c3d10d1f4cb5e9e5e47fca67c55a4b48"
  }
}
```

The finite obstruction is checked independently in JavaScript. Compilation of a Lean theorem with the precise upstream signature and an official checker verdict are separate outstanding steps at the time of this receipt.

## Canonical geometry certificate embedded in Target.lean

The same module implements the W93 canonical clause order. Run `node h3-exact-sat.mjs --w93 --passes 21 --lrat > h3-w93.lrat` and `node h3-exact-sat.mjs --w93 --dimacs > h3-w93.cnf`. The 673,872-byte LRAT stream has SHA-256 `89838b10cd05729541e25bb1a9dfad50e302f7da21939c9117aa780b595dbe4d`. The positive-hint proof retains 3,539 geometric source clauses and 2,641 learned rows. The trace contains 79,886 hint references. The compiled-source packet uses kernel reductions to certify each of the retained rows.

## Reproducing tests of which fixed signs are needed

The W93 mode accepts `--pin-indices` followed by a comma-separated subset of the indices 0 through 7, in the statement order. For example, `node h3-exact-sat.mjs --w93 --pin-indices 0,1 --lrat` uses only the two positive central orientations. Its paired `--dimacs` output replaces omitted unit rows with tautologies so all LRAT references retain their original canonical offsets. An empty quoted argument selects zero pins. The original eight-sign command and the direct all-triples proof keep their original byte streams.
