# Recover the W241 submission commit

The packet contains the Git commit, both changed directory trees, the root tree, and the exact five new Lean files. Its base and prerequisite are recorded in `clean.json`. The SHA-256 of `submission.pack` is `9d0a4344cb4eb8f9aa5dd30592ec4cfe3b6424cfadffdad8bb1950db47f85908`.

In a checkout of the submission repository that contains the base, the following commands recover the commit and inspect its five additions. Set `packet` to the absolute path of this directory.

```sh
sha256sum "$packet/submission.pack"
python3 "$packet/roundtrip.py" "$PWD" "$packet/recovery-check.json"
git index-pack --stdin --fix-thin < "$packet/submission.pack"
git diff --name-status 5dbb5723aa7b8526f006d3357afc53ffe3bee51d 45ce251bd522385c94396dac62280641d4c06631
git rev-parse '45ce251bd522385c94396dac62280641d4c06631^{tree}'
```

The expected tree is `33fbbbe9612f0e522305c2166be476b0cc7df31d`. The round-trip script checks the Git identities of the four necessary base objects, the unique parent, all five paths, file sizes and SHA-256 digests. It operates in a temporary bare repository. A publisher can recover the clean commit without rebuilding the SAT certificates.

The packet is a source checkpoint. The stock checker jobs are tracked separately in the worker receipt directory.
