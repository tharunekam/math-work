# Reading one proof path at immutable PR heads

GitHub's documented schema supports a commit-bound lookup. The example shows one head. Distinct aliases can share a query for up to 50 unique OIDs if the service accepts that workload.

```graphql
query Inspect($sha0: GitObjectID!, $path: String!) {
  repository(owner: "lefttosolve2", name: "open-math-agents") {
    nameWithOwner
    h0: object(oid: $sha0) {
      __typename
      oid
      ... on Commit {
        tree { oid }
        target: file(path: $path) { path oid type mode }
      }
    }
  }
}
```

Set `$path` to `proofs/oeis-a265733.R1.H1.lean`. Fetch only metadata. Root's proposed two-alias `object(oid:...)` and `object(expression:"<oid>:<path>")` shape is also schema-valid. The nested `Commit.file` field binds the path to the resolved commit in the response.

1. Check the scope of any active access or rate hold before making a request. Keep the existing census running. An eventual authorized trial should use an ordinary read token and honor the provider's backoff. For an initial calibration, the pinned canonical commit `e61e86bef86176b0eb2b0ba4987c83a481f344eb` should resolve the registered prerequisite to `98999fa5c80049f5c64c68126e25370ff4d65bf1` and give a successful, explicitly null response for the target. GitHub documents the nullable field. Its error behavior for this workload and the performance of 50 aliases have not been measured.
2. Enumerate the eligible open batch roster using the existing canonical helper and obtain the corresponding PR-head refs with bounded Git reads. Preserve each PR number, immutable SHA, contributor, opening time, batch observation time and exact query response. Reuse results by SHA only.
3. For every response require a successful HTTP response, no GraphQL errors, the expected repository, every requested alias, `__typename == "Commit"`, the exact requested OID, a valid tree OID, and presence of the `target` key. Only then can explicit null represent an observed absent file. Missing commits, malformed/missing keys, ambiguous replies and access/resource errors remain unknown. A non-null path of any Git type requires reconciliation at the corresponding PR head and its exact changed files.
4. Re-enumerate eligible PRs and re-resolve starting head bindings before a filing decision. Check new or moved heads until a complete bounded snapshot is obtained. A moving/incomplete set is inconclusive. Distinguish per-head observations and their times from a single atomic inventory.

If the file is absent at a resolved head, that head contains no added proof at that path. A historical merge base could have contained a file deleted by the head. Such a deletion can still occur in a full changed-path map. The fast reader alone does not reproduce that broader map. Nonbatch filings, signed site receipts and the existing publisher's ownership retain their separate checks.

Primary references: [Repository fields](https://docs.github.com/en/graphql/reference/repos#repository), [Commit fields](https://docs.github.com/en/graphql/reference/commits#commit), [TreeEntry fields](https://docs.github.com/en/graphql/reference/git#treeentry), [GraphQL resource and rate limits](https://docs.github.com/en/graphql/overview/rate-limits-and-query-limits-for-the-graphql-api).
