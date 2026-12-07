# Four exclusions from conditional plane incidence

For bare specimen 323, a completion with regular ternary translations has $D_{41}\notin\{773,1023,1854,1934\}$. The signed sum fixes the third point on each translated line in its signed orbit. If that line passes through a member of a plane, its other two points have equivalent membership in the plane. Each exclusion follows by propagating those equivalences until an originally required incidence equals an originally excluded incidence. The four certificates use 16, 4, 8 and 22 physical line implications respectively. A second Python implementation checked every signed coordinate and every use of an earlier membership. [Exact four-case certificate](https://github.com/tharunekam/math-work/commit/3e61cbb3bae553623ddf1688ec910934eaa751ab).

The 3,481 original marked fragments provide 7,612,947 potential point memberships. The underlying 32-bit little-endian class labels have SHA-256 `ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93`. The frozen one-byte incidence flags have SHA-256 `6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea`. The ledger builder reconstructs both from the signed specimen and verifies both digests. It also reconstructs the 109 original signed directions.

At a checkout containing this directory, run the following from the repository root.

```sh
area=research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership
work=$(mktemp -d)
python3 "$area/prepare-membership-ledger.py" . "$work"
python3 "$area/verify-pencil-membership.py" "$work/physical-6118.bin" "$work/export.groups" "$work/native-initial.txt" "$area/four-physical-contradictions.json"
```

Together with the separately exhausted value 1170, these four values remove 15 signed cells from the 638,175-cell baseline. The 638,190-cell union has SHA-256 `2aaa9ad4d98fee222f6250fb2b511d83cf2ce206d494dc3f223b0121503cebd8`. Exact screening leaves 668 of the original 673 values in the first signed pencil. The next search tests translated planes that share four points, or share three points whose signed sum proves noncollinearity. Each exclusion includes its conditional line evidence and the distinct-point or exteriority certificate for the plane intersection. [Complete signed bitmap](https://github.com/tharunekam/math-work/commit/ebefc03af5cf1313d4f38a814eb6c0b80582acfc) · [668-value search](https://github.com/tharunekam/math-work/actions/runs/47718756566).
