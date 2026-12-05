"""Walk a frozen root roster and its exact canonical children. Run from the snapshot directory.

A local directory flock covers the complete journal read/modify/append operation. Independent
clones must fetch the authoritative branch before editing, build on that exact tip, and push
with an explicit expected-tip lease. Check that the expected tip is an ancestor of HEAD, then
use git push --force-with-lease=REF:EXPECTED origin HEAD:REF. On a rejected lease, discard
the conflicting local decision and replay it against the newly fetched journal. Treat a claim
as owned only after the remote ref and its recorded owner are read back. Do not merge divergent
journal histories. Set WALK_OWNER or pass --owner on active and subsequent owned transitions.
"""
import argparse
import csv
import fcntl
import gzip
import hashlib
import json
import os
import re
import sys
from collections import Counter, defaultdict
from contextlib import contextmanager
from datetime import datetime, timezone
from functools import lru_cache
from pathlib import Path

STEP = re.compile(r"\.R\d+\.H\d+$")
TAIL = re.compile(r"((?:\.R\d+\.H\d+)+)$")
JOURNAL = Path("decisions.jsonl")


def root_of(target):
    return TAIL.sub("", target)


def natural(target):
    return tuple(int(n) for n in re.findall(r"\d+", target[len(root_of(target)):]))


def read_index():
    with gzip.open("roots.tsv.gz", "rt", newline="") as source:
        roots = {row["id"]: row for row in csv.DictReader(source, delimiter="\t")}
    reductions, proofs, statements = defaultdict(list), {}, set()
    families = defaultdict(set)
    missing_roots = set()
    with gzip.open("graph.tsv.gz", "rt") as source:
        for line in source:
            key, folder, value = line.rstrip("\n").split("\t")
            if folder == "reductions":
                parent = key.rsplit(".", 1)[0]
                subs = tuple(key + ".H" + number for number in value)
                reductions[parent].append(subs)
                families[root_of(parent)].update(subs)
            elif folder == "statements":
                statements.add(key)
            else:
                proofs[key] = value
            root = root_of(key.rsplit(".", 1)[0] if folder == "reductions" else key)
            if root not in roots:
                missing_roots.add(root)
    def has_site_result(key):
        return roots.get(key, {}).get("solved") == "true"

    @lru_cache(maxsize=None)
    def established(key):
        if key in proofs:
            return proofs[key] == "solution"
        return any(all(established(child) for child in group) for group in reductions.get(key, ()))

    @lru_cache(maxsize=None)
    def status(key):
        if key in proofs:
            return "canonical-" + proofs[key]
        if has_site_result(key):
            return "site-solved"
        if established(key):
            return "reduction-complete"
        match = STEP.search(key)
        if match:
            parent = key[:match.start()]
            rid = key.rsplit(".", 1)[0]
            if rid in refuted:
                return "refuted-branch"
            older = status(parent)
            if older in {"refuted-branch", "covered-ancestor", "canonical-solution", "canonical-disproof",
                         "canonical-present", "reduction-complete", "site-solved"}:
                return "covered-ancestor"
        if root_of(key) not in roots:
            return "outside-live-roster"
        if key in roots and roots[key]["kind"] == "unformalized" and key not in statements:
            return "needs-statement"
        return "needs-proof"

    refuted = {key.rsplit(".", 1)[0] for key, pol in proofs.items() if pol == "disproof" and STEP.search(key)}
    for root in [*roots, *sorted(missing_roots)]:
        yield root, status(root)
        for child in sorted(families[root], key=natural):
            yield child, status(child)


ELIGIBLE = {"needs-proof", "needs-statement"}
PENDING = {"active", "ready", "submitted"}


def snapshot_epoch():
    # Bind decisions to exact contents and upstream revision, including changes that
    # leave the list of problem IDs and the derived status labels unchanged.
    capsule = {"upstream": json.loads(Path("graph-meta.json").read_text())["upstream"]}
    for name in ["roots.tsv.gz", "graph.tsv.gz"]:
        with open(name, "rb") as source:
            capsule[name] = hashlib.file_digest(source, "sha256").hexdigest()
    return hashlib.sha256(json.dumps(capsule, sort_keys=True).encode()).hexdigest()


@contextmanager
def locked(write):
    # A directory lock has a stable inode even through atomic journal replacement.
    descriptor = os.open(JOURNAL.parent, os.O_RDONLY)
    try:
        fcntl.flock(descriptor, fcntl.LOCK_EX if write else fcntl.LOCK_SH)
        yield
    finally:
        os.close(descriptor)


def append_event(entry):
    entry["utc"] = datetime.now(timezone.utc).isoformat()
    with JOURNAL.open("a", encoding="utf8") as journal:
        journal.write(json.dumps(entry, ensure_ascii=False) + "\n")
        journal.flush()
        os.fsync(journal.fileno())


def journal_state():
    ledger = {}
    epoch = None
    if JOURNAL.exists():
        with JOURNAL.open(encoding="utf8") as journal:
            for number, line in enumerate(journal, 1):
                event = json.loads(line)
                if not line.endswith("\n"):
                    raise ValueError(f"unfinished journal row {number}; recover it from the authoritative ref")
                if event.get("action") == "migrate":
                    if epoch != event["from"] or epoch == event["snapshot"]:
                        raise ValueError(f"discontinuous journal migration at row {number}")
                    mode = event.get("mode", "new-epoch")
                    if mode not in {"new-epoch", "legacy-projection"}:
                        raise ValueError(f"unknown journal migration mode at row {number}")
                    carry = sorted(ledger) if mode == "legacy-projection" else sorted(k for k, row in ledger.items() if row["decision"] in PENDING)
                    if event["carry"] != carry:
                        raise ValueError(f"incorrect migration carry set at row {number}")
                    ledger = {key: ledger[key] for key in carry}
                    epoch = event["snapshot"]
                else:
                    if epoch is not None and event["snapshot"] != epoch:
                        raise ValueError(f"journal epoch switch without migration at row {number}")
                    previous = ledger.get(event["id"], {})
                    if previous.get("decision") in PENDING and previous.get("owner") and previous["owner"] != event.get("owner"):
                        raise ValueError(f"conflicting owners for {event['id']} at journal row {number}")
                    epoch = event["snapshot"]
                    ledger[event["id"]] = event
    active = [key for key, row in ledger.items() if row["decision"] == "active"]
    if len(active) > 1:
        raise ValueError("conflicting active journal entries; reconcile the authoritative ref before resuming")
    return epoch, ledger, active


def dispatch(args, parser):
    order = list(read_index())
    statuses = dict(order)
    if len(statuses) != len(order):
        raise ValueError("duplicate target in frozen order")
    epoch = snapshot_epoch()
    digest = hashlib.sha256("".join(f"{k}\t{s}\n" for k, s in order).encode()).hexdigest()
    prior_epoch, ledger, active = journal_state()
    if args.action == "migrate":
        if not prior_epoch or prior_epoch != args.from_snapshot:
            parser.error(f"recorded journal epoch is {prior_epoch}; source epoch does not match")
        if prior_epoch == epoch:
            parser.error("journal already matches the current snapshot")
        if args.same_legacy_roster and prior_epoch != digest:
            parser.error("legacy projection does not match this exact ordered list of IDs and statuses")
        mode = "legacy-projection" if args.same_legacy_roster else "new-epoch"
        carry = sorted(ledger) if args.same_legacy_roster else sorted(k for k, row in ledger.items() if row["decision"] in PENDING)
        absent = [key for key in carry if key not in statuses]
        ineligible = [key for key in active if statuses.get(key) not in ELIGIBLE]
        missing_owner = [key for key in active if not ledger[key].get("owner")]
        if absent or ineligible or missing_owner:
            parser.error(f"reconcile pending entries on the old snapshot before migration: missing={absent}, ineligible_active={ineligible}, unnamed_active={missing_owner}")
        append_event(dict(action="migrate", mode=mode, snapshot=epoch, **{"from": prior_epoch}, carry=carry, evidence=args.evidence))
        print(f"Migrated to {epoch}; carried {len(carry)} dispositions")
        return
    if prior_epoch and prior_epoch != epoch:
        parser.error(f"journal epoch {prior_epoch} differs from current {epoch}; review the new snapshot then run migrate --from-snapshot {prior_epoch} --evidence REF")
    if not ledger.keys() <= statuses.keys():
        raise ValueError("decision outside roster")
    if args.action == "audit":
        print(json.dumps({"targets": len(order), "ordered_id_status_sha256": digest, "snapshot_epoch": epoch,
                          "snapshot_classes": Counter(s for _,s in order),
                          "recorded_latest": Counter(row["decision"] for row in ledger.values())}, indent=2))
        return
    if args.action == "record":
        if args.id not in statuses:
            parser.error("target absent from this snapshot")
        previous = ledger.get(args.id, {})
        owner = args.owner or os.environ.get("WALK_OWNER", "")
        if previous.get("decision") in PENDING and previous.get("owner") and previous["owner"] != owner:
            parser.error(f"target already owned by {previous['owner']}; use the recorded owner for this transition")
        if args.decision == "active":
            if not owner.strip():
                parser.error("specify the worker with --owner or WALK_OWNER")
            if statuses[args.id] not in ELIGIBLE:
                parser.error(f"target is ineligible: {statuses[args.id]}")
            if active and active[0] != args.id:
                parser.error("finish the current proof before activating another")
            if previous.get("decision") not in {None, "deferred", "reopen", "active"}:
                parser.error("explicitly reopen the previous disposition before activating this target")
        entry = dict(id=args.id, decision=args.decision, reason=args.reason, evidence=args.evidence)
        if owner:
            entry["owner"] = owner
        if all(previous.get(k) == v for k,v in entry.items()):
            return
        append_event({**entry, "snapshot": epoch})
        return
    if args.limit < 1:
        parser.error("limit must be positive")
    if active and not args.deferred:
        print("active\t" + active[0])
        return
    shown = 0
    for ordinal, (key, status) in enumerate(order, 1):
        decision = ledger.get(key, {}).get("decision")
        if args.deferred and decision == "deferred" or (not args.deferred and
                status in ELIGIBLE and decision in {None, "reopen"}):
            print(f"{ordinal}\t{key}\t{status}")
            shown += 1
            if shown == args.limit:
                return


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("audit")
    listing = sub.add_parser("next")
    listing.add_argument("--limit", type=int, default=1)
    listing.add_argument("--deferred", action="store_true", help="Review deferred dispositions in roster order")
    update = sub.add_parser("record")
    update.add_argument("id")
    update.add_argument("decision", choices=["deferred", "active", "ready", "submitted", "merged", "superseded", "reopen"])
    update.add_argument("reason", help="Concrete scope or reason")
    update.add_argument("evidence", nargs="+", help="Exact evidence URLs or immutable repository references")
    update.add_argument("--owner", help="Worker name; defaults to WALK_OWNER")
    rollover = sub.add_parser("migrate", help="Carry active, ready, and submitted entries; revisit other dispositions under the new snapshot")
    rollover.add_argument("--from-snapshot", required=True)
    rollover.add_argument("--same-legacy-roster", action="store_true", help="One-time upgrade of the old projection-only format; keep all dispositions after checking its ordered ID/status digest and reviewing exact pinned files")
    rollover.add_argument("--evidence", nargs="+", required=True, help="Evidence that the snapshot and pending work were reviewed")
    args = parser.parse_args()
    try:
        with locked(args.action in {"record", "migrate"}):
            dispatch(args, parser)
    except (ValueError, KeyError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
