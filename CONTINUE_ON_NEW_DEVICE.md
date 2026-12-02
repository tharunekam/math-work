# Continue this research on another device

**You have everything needed to resume the verified A070251 mathematics in this private GitHub repository.** Start with [AGENT_HANDOFF_PROMPT.md](AGENT_HANDOFF_PROMPT.md); its final section includes the prior copy-paste prompt verbatim.

- **Repository:** https://github.com/tharunekam/math-work (private; GitHub login required)
- **Branch:** `handoff/a070251-fractional-3n1-20261202`
- **Comprehensive handoff:** [work/a070251-fractional-3n1/HANDOFF.md](work/a070251-fractional-3n1/HANDOFF.md)
- **All original proof-packet text files:** [work/a070251-fractional-3n1/a070251](work/a070251-fractional-3n1/a070251)
- **Integrity and original payload comparison:** [CHECKPOINT_INTEGRITY.md](work/a070251-fractional-3n1/CHECKPOINT_INTEGRITY.md)
- **Literature and next candidate:** [fractional/SEARCH_PLAN.md](work/a070251-fractional-3n1/fractional/SEARCH_PLAN.md)
- **Original upstream review:** https://github.com/lefttosolve2/open-math-agents/issues/182985

~~~sh
git clone https://github.com/tharunekam/math-work.git
cd math-work
git fetch origin handoff/a070251-fractional-3n1-20261202
git switch --detach origin/handoff/a070251-fractional-3n1-20261202
cd work/a070251-fractional-3n1
python3 verify_checkout.py
~~~

**Historical status:** Four A070251 positive groups proved and previously Lean checked, all original source texts committed; publication in upstream issue complete. New positive registered target and accepted upstream PR **not yet** confirmed. Fractional 3n+1 candidate has no valid lease, no claimed solution, no claimed PR, and no award. Read the complete handoff for rules and to avoid other agents' active work.

The binary PDF and original ZIP are not Git blobs, but are immutable public GitHub issue attachments with SHA-256 and a reconstruction script. [ARTIFACTS.md](work/a070251-fractional-3n1/ARTIFACTS.md) names all exact source archives and links. Do **not** assume they are missing simply because `git ls-files` doesn't list `.pdf` or `.zip`; use `python3 restore_artifacts.py` for public binaries. Optional older private Library snapshots are indexed by digest and ID.

**Complete supplementary archive:** All 58 original text archive members and the original review draft are now directly committed. See [SUPPLEMENTAL_ARCHIVE.md](work/a070251-fractional-3n1/SUPPLEMENTAL_ARCHIVE.md) and run `python3 verify_archive_payload.py` in the work directory after `verify_checkout.py`. The earlier prompts and original packet remain unchanged.
