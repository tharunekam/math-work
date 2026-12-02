# Restore from any device

Start with [AGENT_HANDOFF.md](AGENT_HANDOFF.md), then:

```sh
python3 restore_checkpoint.py
cd restored
sha256sum -c ../ARCHIVES.sha256
```

On systems without sha256sum, Python already performs every hash check. `python3 restore_checkpoint.py --verify-only` verifies without writing. All 23 originals are recoverable from Git with the Python standard library, no network or external Library needed beyond the initial clone. The script intentionally refuses a changed existing destination or corrupt source mirror. Run it on the clean checkpoint before editing, then work in a separate new research branch/directory. The four binary Pell parts are not separate ZIPs; the script concatenates them in order to recover exactly the original ZIP. Extract original packets into distinct directories and follow each README. Source mirrors are searchable, not a substitute for complete archives and large inputs. Check toolchain versions, dependency license, attribution, current public ownership and actual service status before building or submitting.

Verified source mirror fingerprint SHA-256 c9de9d783b1829569d29dffca8aee8eeec7d51005a4a24fa12e5ffc7d831bc61 (183 sorted lines of repository-relative path, tab, Git blob SHA, newline). Archive transfer verified against original hashes before committing; prior Lean receipts preserved, not newly executed by this archival run.

Unarchived live-worktree files, toolchains/build caches, and the superseded standalone Pell v1 ZIP are not included. No ownership or acceptance follows from archiving. See current status in the handoff, including missing stock-refinement proof source and the limited H1 acceptance.
