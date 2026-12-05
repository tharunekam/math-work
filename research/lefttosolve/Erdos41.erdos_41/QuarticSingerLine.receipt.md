# Shifted quartic plane line and polynomial independence

Source commits on `research/math-fleet/w48`: `e9cf5c0a24e669795819bf0d59454ddced895dc1` for QuarticSingerLine and `f7d9dc59d604dca4a12524dad9ef9a4fd169177a` for QuarticSingerPolynomials. Both compile with Lean 4.33.1, git 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. These modules prove structural properties of the quartic projective model for Erdős 41.

```sh
cd /tmp/w48-discrete-new
export LD_LIBRARY_PATH=/dev/shm/w48-kernel-lib
export LEAN_PATH=$PWD:$PWD/pinned-sysroot:/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/lib/lean
/tmp/w247-stock/lean-4.33.1-linux/bin/lean -j1 -M470 -o QuarticSingerLine.olean QuarticSingerLine.lean
/tmp/w247-stock/lean-4.33.1-linux/bin/lean -j1 -M460 -o QuarticSingerPolynomials.olean QuarticSingerPolynomials.lean
```

Both commands exited 0. Combined stdout:

```text
'Erdos41.QuarticSingerLine.intersection_dependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.QuarticSingerLine.intersection_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos41.QuarticSingerPolynomials.no_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

SHA256:

```text
5392dfe122be7919f626e8d10ea8d8bdd8d99d1619f634ab66af8de03262eb7e  QuarticSingerLine.lean
1483c8a1501c7c0ba9e139b6ed11a0b2f7fb56b8a63f0fb70454678eef8790b5  QuarticSingerLine.olean
fb63e6e96942753593443014b881365453f71d0a50a1598436add3efca2c12cd  QuarticSingerPolynomials.lean
f6a46eadf57c5480f97cc4d465b015c0db9958dbeb735e137a6ea9f8c720fdf9  QuarticSingerPolynomials.olean
```
