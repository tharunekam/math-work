# Bounded D2 semantic proof generation

Session: sess-20261214-0605-46fb. This directory belongs to the existing D2 donor claim.

## Prototype result

The node5-v3 fixture selects the genuinely closed subtree rooted at node-00005 from the immutable hosted block5 snapshot. It retains all four original signed seed rows. Its two q leaves contain131 product terms and9 feasible half witnesses; the independent Fraction checker and unchanged reviewed integer encoder verified all392 matrix entries. The generated root is a conditional core over LinearSystem27. Each child system has28 rows.

Five generated modules connect the original D2 graph/domain to two leaf certificates and the accepted semantic split helper:

1. D2Node5Common uses D2Domain.graph and defines the exact signed seed append chain. Its one finite adjacency theorem binds the emitted14-by14 table to the original graph.
2. D2Node5Leaf0000 and D2Node5Leaf0001 separately prove literal row/beta equality, transport a checked leaf with system_ext, and export their full semantic cores.
3. D2Node5Group0000 applies split_sound to those two cores.
4. D2Node5Root exports the conditional core with the four seed inequalities still present.

The independent contract expands the full27-row premise, dominated witness, homogeneous half mass and original ordered edge energy. It includes finite row/beta identities for the seed system. It does not assert SparseOn.

The local source/contract gates passed, and fourteen bounded acceptance checks passed, including rejection of an open snapshot root, altered immutable digest, duplicate JSON keys, path traversal, noncanonical rational, floating normal entry, missing branch child, a conditional header presented as a complete packet, invalid half weight, a too-small leaf budget, and overwriting an existing output.

The new generated Lean modules have not yet been compiled or kernel-checked. The D2Assemble source and corrected literal contract were separately reported accepted by root in hosted run49237617740. Local numeric and source checks are not a substitute for the upcoming strict gate.

## Reproduce the fixture

Use a checkout in which the exact source commit5e296b9d1bdadce915eef01ff2d9948bdc175304 and its configured archive/audit Git blobs are already present. The generator performs only read-only Git object access and does not fetch or mutate refs. Its Python encoder and checker sources are pinned by SHA256.

From the repository root, with a fresh output directory:

```bash
python verification/erdos128/session-46fb/independent/compact14-bulk/generate_bulk.py \
  --repository . \
  --config verification/erdos128/session-46fb/independent/compact14-bulk/node5-config.json \
  --config-sha256 39ee044c6b55742461337393522f4a416a487abb865756d57384889072c89a66 \
  --stem D2Node5 \
  --output verification/erdos128/session-46fb/independent/compact14-bulk/fixtures/new-node5-run \
  --max-leaves 2 --group-branches 2
```

The committed fixture is under fixtures/node5-v3. Its support-spec.json has8 owned modules,51 named audit targets including borrowed targets, and19 expected compile/kernel pairs when combined with the four original and six Compact14 dependencies. A copy of that spec is provided at harness/specs/d2node5-bulk.json. Root owns freezing, activating and publishing any hosted check.

The input archive and original audit remain bound at their existing immutable repository paths. They are not duplicated into the fixture. Selected raw records, exact integer data, the full config, generator receipt and gate receipt are retained.

## Exact path and scaling rules

Every original split is encoded using q=denominator(40*b), row A=q*a, beta B=40*q*b. The same encoding is used for literal rows, dual multipliers, products and branch assembly. The reviewed encoder rechecks every rational-to-integer identity.

For the negative child, the append chain uses the actual function fun i => -a i. Printing a separate table of negative integers is not sufficient for definitional equality at split_sound. Original ancestor split/sign data is recovered from the authenticated snapshot and preserved even in the seed chain. Literal finite row proofs then bind those functional signed chains to the printed integer tables.

Branch theorems are generated in postorder and placed in groups bounded by --group-branches (at most32). Every group imports only its earlier child cores. No global CheckTree evaluation is emitted. Generation is bounded by an explicit leaf budget (at most4096), depth128,512KiB per generated module and64MiB total Lean source. The default leaf budget is8.

Only two input forms are accepted: a complete packet rechecked by the pinned exact checker, or a genuinely closed subtree of an immutable Git-bound snapshot. A subtree with any missing child is rejected before emitting source. The generated root always states its actual seed system, and no donor theorem is generated even for a root packet.

## Next scoped use

The same generator can target the now-closed original root-left subtree from hosted block6 after that conditional tree is authenticated. Its positive root row must remain in the exported core. The remaining root-right region is separate and open until exact completion is independently established.

These modular files are research components. They are not automatically valid standalone upstream submissions: the registered checker currently has its own import and proof-size constraints. No official checker change, registered verdict, full oriented-root proof, or complete D2 donor is claimed here.
