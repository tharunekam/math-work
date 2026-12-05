"""Check the registered part-002 dependency on one numbered upstream main commit."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path

from complete_coverage import inspect_group, merge_cache, REPO, SHA
from deployment_delta import BASELINE, describe_matches, registered_plan, timestamp


def inspect(head, ledger, plan_directory, previous, output):
    assert SHA.fullmatch(head)
    expected, _ = registered_plan(plan_directory)
    batches = json.loads((plan_directory / "batches.json").read_bytes())
    required, = batches[1]["requires_paths"]
    assert batches[1]["after"] == [batches[0]["id"]] and batches[0]["paths"] == [required]
    raw = ledger.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == BASELINE
    cache = {}
    merge_cache(cache, [json.loads(s) for s in lzma.decompress(raw).splitlines()])
    for path in previous:
        record = json.loads(path.read_bytes())
        assert record["required_source"] == required and record["required_sha256"] == expected[required]
        for prior in record["heads"]:
            matches = {p:v["git_blob"] for p,v in prior["matches_under_exact_wings"].items()}
            merge_cache(cache,[{"dirs":prior["source_directory_trees"], "matches":matches}])
    prior_dirs = set(cache)
    row, = inspect_group(REPO,[{"repository":REPO,"head":head}],cache,output.parent)
    describe_matches([row],expected)
    matches = row.get("match_details",{})
    result = matches.get(required)
    details = {"head":head,"source_directory_trees":row["dirs"],"matches_under_exact_wings":matches,
               "root_path_result":result,"part002_prerequisite_exact":bool(result and result["comparison"]=="same registered source")}
    record = {"upstream":REPO, "scope":"Exact upstream commit and the sole registered part-002 prerequisite.",
              "inspected_at":timestamp(),"required_source":required,"required_sha256":expected[required],
              "part002_requires":[required],"heads":[details],"frozen_head_ledger_sha256":BASELINE,
              "freshly_verified_source_directory_trees":len(set(row["dirs"].values()) - prior_dirs)}
    output.write_text(json.dumps(record,indent=2,sort_keys=True)+"\n")
    return dict(details, freshly_verified_source_directory_trees=record["freshly_verified_source_directory_trees"])


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("head")
    for name in ("baseline","plan","out"):
        parser.add_argument(name,type=Path)
    parser.add_argument("--prior",type=Path,action="append",default=[])
    args=parser.parse_args()
    print(json.dumps(inspect(args.head,args.baseline,args.plan,args.prior,args.out),sort_keys=True))
