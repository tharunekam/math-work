# Recover the verified W241 H2 submission

The clean five-file commit is `592e99493217be7698e0f093a2a849506065e164`, directly parented on upstream `f67633102b0cb67f3eddd399075348ff0ff6efe7`. Its tree is `b791eaefc53c7872783357d143e54813582cb0c4`. The submission pack is 838,236 bytes with SHA-256 `806f2f925a7f570d9cd77e593edfad4d9d824f6ef85750f5cd0ef97152db3d36`.

In a checkout containing the recorded upstream base, these commands recover the commit. Set `packet` to this directory's absolute path.

```sh
sha256sum "$packet/submission.pack"
git index-pack --stdin --fix-thin <"$packet/submission.pack"
git diff --name-status f67633102b0cb67f3eddd399075348ff0ff6efe7 592e99493217be7698e0f093a2a849506065e164
git rev-parse '592e99493217be7698e0f093a2a849506065e164^{tree}'
```

The diff consists of the reduction and four proofs in `clean.json`. The official first-pass receipts are archived individually under `../../receipts/primary`. The second stock run is [47521300367](https://github.com/tharunekam/math-work/actions/runs/47521300367). The result files in this directory independently confirm that four original Git objects suffice to reconstruct the five files and their exact commit. The registered fork branch is `batch/w241-erdos107-h2-four-cases-f6763310`.

## Publish the verified clean branch

The ordered group contains precisely the five additions in `clean.json`. Run the following from the submission checkout after recovering the pack. Use the prepared title and body from this directory. The ordinary push requires a fast-forward from the recorded fork base.

```sh
git push https://github.com/tharunekam/open-math-agents.git 592e99493217be7698e0f093a2a849506065e164:refs/heads/batch/w241-erdos107-h2-four-cases-f6763310
gh api -X GET repos/lefttosolve2/open-math-agents/pulls -f state=all -f base=main -f head=tharunekam:batch/w241-erdos107-h2-four-cases-f6763310 --jq '.[] | [.number,.state,.html_url,.head.sha] | @tsv'
```

If that lookup returns an open PR at the exact checked head, use its URL. If it returns no existing filing, open the batch with the verified description.

```sh
IFS= read -r batch_title <"$packet/PR_TITLE.txt"
gh pr create --repo lefttosolve2/open-math-agents --base main --head tharunekam:batch/w241-erdos107-h2-four-cases-f6763310 --title "$batch_title" --body-file "$packet/PR_BODY.md"
```

After a timeout or 502, repeat the exact head lookup before retrying PR creation. Check the signed and pending indices for every path in `READY.json` before using this direct route if the central publisher has already taken the group.
