"""Walk a frozen root roster and its exact canonical children. Run from the snapshot directory."""
import argparse
import csv
import gzip
import hashlib
import json
import os
import re
import sys
from collections import Counter, defaultdict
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


def load():
    order = list(read_index())
    ids = [key for key, _ in order]
    set_ids = set(ids)
    if len(ids) != len(set_ids):
        raise ValueError("duplicate target in frozen order")
    digest = hashlib.sha256("".join(f"{k}\t{s}\n" for k, s in order).encode()).hexdigest()
    ledger = {}
    if JOURNAL.exists():
        for line in JOURNAL.read_text().splitlines():
            event = json.loads(line)
            if event["id"] not in set_ids:
                raise ValueError("decision outside roster")
            ledger[event["id"]] = event
    return order, digest, ledger


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("audit")
    listing = sub.add_parser("next")
    listing.add_argument("--limit", type=int, default=1)
    listing.add_argument("--deferred", action="store_true", help="Revisit temporary dispositions in roster order")
    update = sub.add_parser("record")
    update.add_argument("id")
    update.add_argument("decision", choices=["deferred", "active", "ready", "submitted", "merged", "superseded", "reopen"])
    update.add_argument("reason", help="Concrete scope or reason")
    update.add_argument("evidence", nargs="+", help="Exact evidence URLs or immutable repository references")
    args = parser.parse_args()
    order, digest, ledger = load()
    if args.action == "audit":
        print(json.dumps({"targets": len(order), "ordered_id_status_sha256": digest,
                          "snapshot_classes": Counter(s for _,s in order),
                          "recorded_latest": Counter(row["decision"] for row in ledger.values())}, indent=2))
        return
    active = [key for key, event in ledger.items() if event["decision"] == "active"]
    if args.action == "record":
        if args.id not in dict(order):
            parser.error("target absent from this snapshot")
        if args.decision == "active" and any(key != args.id for key in active):
            parser.error("finish the current proof before activating another")
        entry = dict(id=args.id, decision=args.decision, reason=args.reason, evidence=args.evidence)
        previous = ledger.get(args.id, {})
        if all(previous.get(k) == v for k,v in entry.items()):
            return
        entry["utc"] = datetime.now(timezone.utc).isoformat()
        entry["snapshot"] = digest
        with JOURNAL.open("a", encoding="utf8") as journal:
            journal.write(json.dumps(entry, ensure_ascii=False) + "\n")
            journal.flush()
            os.fsync(journal.fileno())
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
                status in {"needs-proof", "needs-statement"} and decision in {None, "reopen"}):
            print(f"{ordinal}\t{key}\t{status}")
            shown += 1
            if shown == args.limit:
                return


if __name__ == "__main__":
    main()
