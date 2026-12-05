"""Check the exact large-search domain and combine the nine verified receipts."""

import argparse
import json
from collections import Counter
from pathlib import Path

from verify import verify_row


def aggregate(paths):
    source = "1272afb55a5b1bea26d24b3e6ce27919aa154c9d"
    run = 47475953816
    expected = {32:(43690,3), 128:(8192,6)}
    grouped = {q:{} for q in expected}
    for path in paths:
        report = json.loads(path.read_text())
        assert report["source_commit"] == source and report["run_id"] == run
        assert report["artifact_digest"] == "sha256:" + report["archive_sha256"]
        q, first = report["q"], report["first"]
        assert q in expected and first not in grouped[q]
        size, segments = expected[q]
        assert report["size"] == size and first in range(0,size*segments,size)
        assert report["hosted_receipt"]["verified_trials"] == size
        group, = report["hosted_receipt"]["groups"]
        assert group["trials"] == size and (group["q"],group["seed"],group["sweeps"]) == (q,650030,2048)
        assert sum(group["histogram"].values()) == size
        assert list(verify_row(group["best"])) == group["best_chart_counts"]
        assert group["best"]["count"] == max(map(int,group["histogram"]))
        grouped[q][first] = (group,report)
    fields = []
    for q, parts in grouped.items():
        size, segments = expected[q]
        assert sorted(parts) == list(range(0,size*segments,size))
        hist = Counter()
        evidence = []
        operations = 0
        for first,(entry,report) in sorted(parts.items()):
            hist.update(entry["histogram"])
            operations += entry["add_attempts"]
            evidence.append({"first":first,"count":size,"artifact_id":report["artifact_id"],
                             "archive_sha256":report["archive_sha256"]})
        best = max((x[0] for x in parts.values()),key=lambda x:(x["best"]["count"],-x["best"]["trial"]))
        fields.append({"q":q,"trials":size*segments,"histogram":dict(hist),
                       "attempted_additions":operations,"best":best["best"],
                       "best_marks_per_window":best["best_chart_counts"],"evidence":evidence})
    return {"source":source,"actions_run":run,"verified_trials":sum(x["trials"] for x in fields),
            "root_status":"IN_PROGRESS","fields":fields}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("receipts",nargs="+",type=Path)
    cli.add_argument("--output",type=Path,required=True)
    opts = cli.parse_args()
    opts.output.write_text(json.dumps(aggregate(opts.receipts),indent=2)+"\n")
