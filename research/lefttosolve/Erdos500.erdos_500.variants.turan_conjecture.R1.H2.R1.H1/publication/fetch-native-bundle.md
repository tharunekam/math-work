# Fetch the W251 submission commit

In an open-math-agents checkout, set `bundle` to the local path of `w251-50b487d.bundle`. The first command fetches its required upstream parent.

```sh
git fetch --no-tags https://github.com/lefttosolve2/open-math-agents.git ad78acf0029670cdf1366658e09e2b5240a2f2da
git bundle verify "$bundle"
git fetch --no-tags "$bundle" refs/heads/w251-erdos500-turan-restricted
git rev-parse FETCH_HEAD
```

The expected commit is `50b487d58ec3edabf979cc0d6358438f434c053d`. It adds the single proof recorded in `packet.json`.
