# Independent review of the w05 checkpoint tree planner

**Pass for the reviewed planner.** SHA-256 of `math-runtime/prepare-w05-tree.py` was `24b08ecc02d45a4a4b0adc765c176fdc595bd0ae469851a2d62b4bca7e416b7e`. A local Git 2.56.1 repository agreed with its predicted SHA-1 tree before and after the update. The fixture used a single temporary local repository, with Git transports disabled and no configured remote.

## Git independently constructs the expected tree

I staged ordinary files, an executable and a symbolic link into a local index. I added a mode-160000 gitlink with a deliberately missing commit using `git update-index --cacheinfo`. I used `git write-tree --missing-ok` to construct the directories and `git mktree --missing -z` to attach an explicit empty directory to the root. The complete input to the planner came from `git ls-tree -r -t -z`, with 24 entries.

The fixture contains a directory named `sort` beside `sort.a` and `sort0`, a Unicode path, and a filename containing both a tab and a newline. The update adds the three names `phase.`, `phase/δ.txt`, and `phase0` under the authorized run directory. This forces Git’s directory-specific byte ordering in both the base and updated trees. The state preimage is an existing regular file. An existing payload leaf with identical content is included in the wire to exercise idempotency.

| Check | Independent Git object | Planner result |
|---|---|---|
| Base tree and unchanged-content request | `7fc159c899df3002475e2ffd6a17cb67134a2aa0` | Identical |
| Base worker state blob | `58c095a5f1f0c29fd719e6351201ae8c2d4318ab` | Preimage authenticated |
| Updated worker state blob | `d38c4e1853804381ac3180c1d1acf5a9dff267b8` | Identical |
| Updated root tree | `22e4ab3eace768335f42e7b4e6214926b03fab2c` | Identical |
| Empty subtree preserved in both roots | `4b825dc642cb6eb9a060e54bf8d69288fbee4904` | Identical through root verification |

I constructed the expected updated tree independently by staging just the four changed paths and repeating the Git plumbing operations. `git diff-tree --no-renames -r` reported exactly one regular-file update to worker state and three regular-file additions under the new run. The planner counted 11 original non-directory entries outside the wire as preserved.

## Append-only guards

Seventeen malformed or unauthorized variants were rejected. They covered overwriting an existing payload, replacing a tree with a blob, stripping executable or symbolic-link modes, adding descendants beneath ordinary files, symlinks or gitlinks, escaping the approved prefix, parent traversal, duplicate wire paths, conflicting new file and directory paths in both orders, wrong worker identity, wrong state preimage, and truncated or incomplete recursive snapshots.

The seventeenth check addressed a discrepancy spotted during source review. The earlier planner validated the supplied content but allowed extra element fields. The reviewed revision enforces exactly `path`, `mode`, `type`, and `content`. It rejected a synthetically supplied `sha: null` alongside valid content. This binds the planned data to the fields sent by a content-based tree request.

## Publication boundary

This review establishes tree and blob identity for the planner’s supported UTF-8 inputs. Publishing still requires the authenticated branch head to bind the supplied base tree and worker-state preimage. The caller should submit the reviewed elements with precisely that base tree, compare the returned tree SHA with the prediction, bind it into a commit whose parent is the authenticated head, and use a non-force reference update. The independent fixture does not establish a current worker lease or approve the semantic contents of a state update. No repository reference was published during this review.
