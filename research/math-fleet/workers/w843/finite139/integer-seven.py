"""Recheck all fixed-prime buckets and every weighted leaf with Python integers."""
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
FIXED = (2, 3, 5, 7)
WIDTH = 414
PRIMES = tuple(n for n in range(2, 140) if all(n % k for k in range(2, n)))


def occupied(residues, index):
    return any(index % p == r for p, r in zip(FIXED, residues, strict=True))


def check_plan(plan):
    universe = {(0, *rest) for rest in product(range(3), range(5), range(7))}
    decode = lambda label: (0, *map(int, label.split("-")))
    sources = {decode(label) for label in plan["representatives"]}
    if len(sources) != 18 or not sources <= universe:
        raise ValueError("incorrect source buckets")
    seen = set(sources)
    count = 0
    for row in plan["transports"]:
        source, target = decode(row["source"]), decode(row["target"])
        sign, shift = row["sign"], row["shift"]
        if source not in sources or target not in universe - seen or sign not in (1, -1):
            raise ValueError("invalid transport pair")
        if any((sign * v + shift) % p != w for p, v, w in zip(FIXED, source, target, strict=True)):
            raise ValueError("invalid fixed assignment pullback")
        for n in range(1, WIDTH + 1):
            if occupied(source, n):
                continue
            moved = sign * n + shift
            if not 1 <= moved <= WIDTH or occupied(target, moved):
                raise ValueError("surviving site does not land on a surviving site")
            for p in PRIMES:
                if sign * ((moved % p) - shift) % p != n % p:
                    raise ValueError("unfixed prime residue does not pull back")
                count += 1
        seen.add(target)
    if seen != universe or count != plan["identities"]:
        raise ValueError("missing target or congruence")
    return count


def verify_piece(row, expected):
    if (row["cutoff"], row["length"], row["profile"]) != (139, WIDTH, expected):
        raise ValueError("incorrect cutoff, width or fixed assignment")
    counts = {"splits": 0, "leaves": 0, "arms": 0, "least_margin": None, "max_weight": 0, "weighted_sites": 0}

    def visit(node, fixed):
        if "prime" in node:
            p, children = node["prime"], node["children"]
            if p not in PRIMES or p in fixed or len(children) != p:
                raise ValueError("invalid residue partition")
            counts["splits"] += 1
            counts["arms"] += p
            for r, child in enumerate(children):
                visit(child, fixed | {p: r})
            return
        pairs = node["sites"]
        if node["type"] != "weights" or not pairs or len(dict(pairs)) != len(pairs):
            raise ValueError("invalid leaf structure")
        for n, w in pairs:
            if type(n) is not int or type(w) is not int or not 1 <= n <= WIDTH or w <= 0:
                raise ValueError("invalid weighted site")
            if any(n % p == r for p, r in fixed.items()):
                raise ValueError("site already covered by fixed residues")
        capacity = 0
        for p in PRIMES:
            if p in fixed:
                continue
            mass = Counter()
            for n, w in pairs:
                mass[n % p] += w
            capacity += max(mass.values())
        margin = sum(w for _, w in pairs) - capacity
        if margin <= 0:
            raise ValueError("a residue cover is not excluded")
        counts["leaves"] += 1
        counts["weighted_sites"] += len(pairs)
        counts["max_weight"] = max(counts["max_weight"], *(w for _, w in pairs))
        old = counts["least_margin"]
        counts["least_margin"] = margin if old is None else min(margin, old)

    visit(row["tree"], dict(zip(FIXED, expected, strict=True)))
    if counts["leaves"] != counts["arms"] + 1 - counts["splits"]:
        raise ValueError("wrong rooted tree count")
    return counts


def main():
    output = Path(sys.argv[1]).resolve()
    output.mkdir(parents=True, exist_ok=True)
    plan = json.loads((HERE / "alignment-seven.json").read_bytes())
    if json.loads(subprocess.check_output(["node", str(HERE / "plan-seven.mjs")])) != plan:
        raise ValueError("original exhaustive affine census changed")
    identities = check_plan(plan)
    helper = HERE.parent / "operations/archive_worker_receipt.py"
    spec = spec_from_file_location("archive_w843", helper)
    archive = module_from_spec(spec)
    spec.loader.exec_module(archive)
    pending, receipts = [], []
    for phase in plan["representatives"]:
        b, c, r = phase.split("-")
        label = b + c + "-" + r
        dest = output / (label + ".json")
        existing = HERE / "pieces" / dest.name
        if existing.exists():
            dest.write_bytes(existing.read_bytes())
        else:
            with dest.open("wb") as out:
                subprocess.run(["node", str(HERE / "phase-piece.mjs"), b+c, r], stdout=out, check=True)
        original = dest.read_bytes()
        checked = verify_piece(json.loads(original), [0, int(b), int(c), int(r)])
        other = json.loads(subprocess.check_output(["node", str(HERE / "check-piece.mjs"), str(dest)]))
        if checked != other["proof"]:
            raise ValueError("Python and BigInt replay disagree")
        entry = {"phase": phase, "file": dest.name, "sha256": sha256(original).hexdigest(),
                 "bytes": len(original), "proof": checked}
        receipts.append(entry)
        print(json.dumps(entry), flush=True)
        if "GH_TOKEN" in os.environ and not existing.exists():
            try:
                archive.preserve(original, entry, "research/math-fleet/workers/w843/finite139/pieces/" + dest.name,
                                 "W843 Erdős687 cutoff 139: verify source bucket " + phase + " by two integer checkers")
            except (ValueError, RuntimeError, subprocess.SubprocessError) as exc:
                pending.append({"phase": phase, "reason": str(exc)})
    if len(receipts) != 18:
        raise ValueError("the complete source family is missing")
    manifest = {"cutoff": 139, "width": WIDTH, "explicit_source_classes": receipts,
                "covered_buckets": 105, "transports": 87, "checked_residue_identities": identities,
                "weighted_leaves": sum(a["proof"]["leaves"] for a in receipts),
                "lean_kernel_for_all_buckets": "separate check", "worker_uploads_to_reconcile": pending}
    blob = (json.dumps(manifest, indent=2) + "\n").encode()
    (output / "complete-integer.json").write_bytes(blob)
    print(json.dumps(manifest), flush=True)


if __name__ == "__main__":
    main()
