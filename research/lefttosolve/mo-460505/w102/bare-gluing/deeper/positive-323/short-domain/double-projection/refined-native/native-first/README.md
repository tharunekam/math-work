# The 72-way native-first split for specimen 323

A completion with D(1297)=1834 has exactly two remaining candidate tables for its obligatory primary vector plane, indexed 1857 and 1861. Under primary 1857, the original native signed orbit D(17)=742 must lie in one of 41 signed vector planes. Under primary 1861, it must lie in one of 31. These lists follow from the exhaustive 121-space, 13,068-signed-table censuses and their positive off-line capacity deductions in the parent directory. The native table can be chosen before deciding the host of D(271)=850. Every record in this directory leaves the signed value D(850) free.

All 72 tables in `complete-domain.json` also occur in the independently computed 60,217-row unconditional native catalogue. Each pair of `primary` and zero-based `index` identifies one physical signed table. A data file such as `1857-00.json` closes exactly that table. A model-completion deduction requires a positive exclusion file for every remaining index in the corresponding primary list.

## Cold verification

From the W102 short-domain directory prepare the common original geometry and both primary input partitions.

```sh
w=$(mktemp -d)
python replay-signed850-hosts.py --work "$w/cold"
python double-projection/prepare-double-projection.py "$w/cold" . "$w/prepared"
p=double-projection/refined-native
for k in 1857 1861; do
  node "$p/saturate-primary-native.mjs" "$w/cold/geometry45.bin" "$w/prepared" "$k" "$p/primary-45-fixed-points.json" "$w/fixed-$k.bin" "$w/fixed-classes-$k.bin" || exit 1
  node "$p/verify-primary-native-census.mjs" . "$w/cold/geometry45.bin" "$w/fixed-$k.bin" "$p/primary-$k-native-17.json" || exit 1
done
node "$p/verify-native-first.mjs" . "$w/cold/geometry45.bin" "$w/fixed-classes-1857.bin" "$w/fixed-1857.bin" "$p/native-first/1857-00.json"
```

The cold verifier rebuilds the two successive restricted pencil ledgers when the proof uses later compulsory native host choices. It checks all finite marked assignments, each positive physical exclusion, and every required joint assignment. A direct membership conflict can instead use a positive equality path from one signed physical membership to an established exterior. A direct capacity proof certifies a component of at least 25 off-line points in one pencil. Each reconstructed physical ledger has an immutable SHA256 checksum.

The six one-primary native censuses and the independently enumerated conditional 72,402-cell signed delta remain separate from the endpoint of this 72-case split. They can be replayed using `verify-primary-native-census.mjs` and `verify-primary-native-signed-delta.py`.
