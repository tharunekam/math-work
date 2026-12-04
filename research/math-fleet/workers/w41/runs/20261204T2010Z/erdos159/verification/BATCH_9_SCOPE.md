# Batch 9: explicit edge-pair membership interface

Run 47422800245 passed compilation and full independent signature guards for
fourteen modules, including general trace coupling, the private cover, and
the arithmetic bound. Their fifty-six named axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`; the separately derived
`attempt-8-subset-analysis.json` records precisely this successful subset.
The whole requested batch failed because the representative-edge conversion
timed out during definitional expansion of a filtered finite set. The final
all-private theorem consequently could not import its dependency. The
original failed artifact is preserved unchanged in `attempt-8`.

The next source revision adds an explicit membership lemma for the literal
root-pair finite set and uses that theorem in the bijection proof. The actual
edgeFinset cardinality target and all graph hypotheses remain unchanged.
This adds one independent full signature and one axiom report, for sixty-three
requested declarations in sixteen modules.

The accompanying criticality research note proves exact reductions and a
Hall-type alternating exchange restriction, and supplies finite checks. It
also proves that edge-criticality alone cannot ensure a positive fraction of
private roots: odd cycles are counterexamples. Those research claims are
hand proofs and exact finite experiments, not Lean-verified statements.

The general fixed-power Ramsey bound remains unproved. The exact root still
has one `sorry`; this batch cannot be submitted as a solution of Erdős 159.
