"""Read unmodified original verdicts from the two registered physical proof producers."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
from urllib.request import Request, urlopen

import read_official_lanes as early
import read_replacement_lanes as regional


def github(run):
    address = f"https://api.github.com/repos/tharunekam/math-work/actions/runs/{run}/artifacts?per_page=100"
    with urlopen(
        Request(address, headers={"User-Agent": "W113 physical original verification"}), timeout=35
    ) as response:
        page = json.load(response)
    assert page["total_count"] == len(page["artifacts"])
    return page["artifacts"]


def collect(repository, cache, regions, metadata=None):
    active = {r: regional.source_inputs(r, repository) for r in regions}
    runs = sorted({early.RUN if r == 0 else regional.RUN for r in active})
    if metadata is None:
        with ThreadPoolExecutor(max_workers=2) as pool:
            metadata = dict(zip(runs, pool.map(github, runs)))
    receipts = {}
    all_sources = {}
    for run in runs:
        for artifact in metadata[run]:
            if run == early.RUN:
                match = re.fullmatch(r"w113-early-c00-lane-(\d+)-" + early.HEAD, artifact["name"])
                if match is None:
                    continue
                cell, lane = 0, int(match.group(1))
            else:
                match = re.fullmatch(
                    r"w113-physical-c(4|8)-lane(\d+)-" + regional.HEAD, artifact["name"]
                )
                if match is None:
                    continue
                cell, lane = map(int, match.groups())
            if cell not in active:
                continue
            assert (cell, lane) not in receipts
            sources, groups = active[cell]
            if cell == 0:
                targets = [
                    dict(
                        file=p, sha256=sources[p]["source_sha256"], bytes=sources[p]["source_bytes"]
                    )
                    for p in groups[lane]
                ]
                got = early.verify(artifact, lane, targets, early.load_bytes(artifact, cache))
                decisions = [
                    dict(
                        path=t["source"],
                        source_sha256=t["sha256"],
                        **{k: v for k, v in t.items() if k not in ("source", "sha256")},
                    )
                    for t in got["targets"]
                ]
            else:
                got = regional.verify(artifact, cell, lane, sources, groups, cache)
                decisions = got["decisions"]
            for row in decisions:
                assert row["path"] not in all_sources
                all_sources[row["path"]] = row
            receipts[(cell, lane)] = {
                "region": cell,
                "lane": lane,
                "artifact": {k: artifact[k] for k in ("id", "name", "size_in_bytes", "digest")},
                "decisions": decisions,
            }
    counts = Counter(t["decision"] for t in all_sources.values())
    results = [r for _, r in sorted(receipts.items())]
    return {
        "original_checker": early.CHECKER,
        "formal_conjectures": early.FORMAL,
        "producer_runs": runs,
        "physical_archive_sha256": {r: regional.PIN[r] for r in active},
        "hash_checked_source_tar_members": {r: len(s) for r, (s, _) in active.items()},
        "physical_cases": sum(len(g) for _, groups in active.values() for g in groups),
        "original_artifacts": len(receipts),
        "decisions": dict(counts),
        "accepted_proofs": sum(
            p.startswith("proofs/") and r["decision"] == "accepted" for p, r in all_sources.items()
        ),
        "accepted_reductions": sum(
            p.startswith("reductions/") and r["decision"] == "accepted"
            for p, r in all_sources.items()
        ),
        "regions": {
            r: sum(
                t["decision"] == "accepted"
                for e in results
                if e["region"] == r
                for t in e["decisions"]
            )
            for r in sorted(active)
        },
        "receipts": results,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("repository", type=Path, help="Local clone containing original packet commits.")
    p.add_argument("cache", type=Path, help="Authenticated original ZIP download cache.")
    p.add_argument("output", type=Path)
    p.add_argument("--regions", type=int, nargs="+", choices=[0, 4, 8], default=[0, 4, 8])
    a = p.parse_args()
    document = collect(a.repository, a.cache, a.regions)
    a.output.parent.mkdir(parents=True, exist_ok=True)
    a.output.write_text(json.dumps(document, indent=2, sort_keys=True) + "\n")
    print(
        json.dumps(
            {k: v for k, v in document.items() if k not in ("receipts", "physical_archive_sha256")}
        )
    )
