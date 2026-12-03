# Read-only reconstruction of two known GitData commits

Both known unsigned commits reproduce byte for byte from their public GitData fields using `-0600` for the author and committer offsets and appending zero bytes to the returned message. A literal `+0000` offset changes the commit ID, even though the REST API presents the times as UTC. Python SHA-1 and `git hash-object -t commit --stdin` independently give each original ID. This Git command hashes input without writing an object.

| Known ID | UTC time in GitData | Payload bytes |
| --- | --- | ---: |
| `fd56654fddaeb34fd48d4ef97711f07373f92ada` | 2026-12-03 23:25:55 | 330 |
| `394d99b88e671f11fbf56fc73d3fc71422e62834` | 2026-12-03 23:03:32 | 326 |

In both cases, `author` and `committer` are `Tharun <87104995+tharunekam@users.noreply.github.com>`. The payload consists of the `tree` line, the `parent` line, the `author` line, and the `committer` line, in that order. Each identity line ends in the integer Unix timestamp and `-0600`. One blank line precedes the exact UTF-8 message. Neither known message has a trailing newline. The object ID is SHA-1 of `commit `, the ASCII decimal payload byte count, a zero byte, and the payload. The calibration script and all input and output records are in this directory. [First known commit](https://github.com/tharunekam/math-work/commit/fd56654fddaeb34fd48d4ef97711f07373f92ada) · [Second known commit](https://github.com/tharunekam/math-work/commit/394d99b88e671f11fbf56fc73d3fc71422e62834)

## What the timed-out write establishes

GitHub documents the default author as the authenticated user with the current time. The default committer uses the author's information. The connector's creation tool exposes the repository, tree, parent, optional additional parents and exact message. It exposes no explicit author, committer, or timestamp fields. Neither the REST contract nor the two calibrations guarantee the raw timezone spelling for a different repository or the time when a timed-out request was processed. [GitHub REST documentation](https://docs.github.com/en/rest/git/commits#create-a-commit)

For the known proposal intent, the root tree is `02c0cfc83cc7a36e863f141f862ec27c2e1b13e2` and the sole parent is `37eb90517bc40d91aab4112d53f71fa90b2eed4e`. An exact candidate requires the literal message sent in that call and a possible server creation second. When the two calibration assumptions hold, there is one candidate ID per possible second. A client timeout can precede delayed server processing, so a finite candidate window is a hypothesis unless a server timestamp independently establishes the creation interval.

The existence of the tree and blob, an unchanged branch and a candidate hash derived offline do not establish that a commit object exists. A positive, authorized GitData readback in the intended fork with matching ID, exact tree, one parent and exact message could establish object existence. The branch head and upstream PR would require their own readbacks. A miss or an uncertain response cannot establish that a timed-out write had no effect. No candidate URL was queried in this calibration, and no Git ref, Git object or PR was written.
