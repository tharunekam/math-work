"""Cross-check the preserved Git and kernel receipts for the 72 upstream filings."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def read(name):
    data = (ROOT / name).read_bytes()
    return json.loads(data), sha256(data).hexdigest()


def require(test, detail):
    if not test:
        raise ValueError(detail)


def indexed(rows, key="pr"):
    result = {row[key]: row for row in rows}
    require(len(result) == len(rows), "Duplicate PR identifier")
    return result


def main():
    metadata, metadata_digest = read("prior-merged-pr-metadata.json")
    history, history_digest = read("previous-merged-fleet-receipt.json")
    verdicts, _ = read("historical-accepted-verdicts.json")
    replacements, _ = read("previous-merged-replacements.json")
    require(history["input_metadata_sha256"] == metadata_digest, "Input metadata digest")
    require(verdicts["input_receipt_sha256"] == replacements["original_receipt_sha256"] == history_digest,
            "Receipt digest linkage")
    require(history["main_snapshot"] == replacements["snapshot"], "Snapshot mismatch")

    meta = indexed(metadata)
    landings = indexed(history["records"])
    checks = indexed(verdicts["records"])
    later = indexed(replacements["records"], "original_pr")
    require(set(meta) == set(landings) == set(checks) and len(meta) == 72, "Original PR coverage")
    require(set(later) == {n for n, r in landings.items() if r["merge_blob"] != r["main_blob"]},
            "Replacement PR coverage")
    counts = Counter()
    for n, land in landings.items():
        original, check = meta[n], checks[n]
        require(original["changed_files"] == 1 and land["merge_parent_single_path_confirmed"], n)
        require(original["head"] == land["head"] == check["original_head"], n)
        require(original["merge"] == land["merge"] and original["merged_at"] == land["merged_at"], n)
        require(land["head_blob"] == land["merge_blob"] == check["submitted_blob"], n)
        require("proofs/" + original["target"] + ".lean" == land["changed_path"] == check["submitted_path"], n)
        raw = check["raw_verdict"]
        verdict = json.loads(raw)
        digest = sha256(raw.encode()).hexdigest()
        require(verdict["problem"] == original["target"] and verdict["verdict"] == "accepted", n)
        evidence = check["axiom_evidence"]
        if check["source"] == "check-proof artifact":
            require(digest == check["member_sha256"] and verdict["file"] == land["changed_path"], n)
            require(verdict["ok"] and not verdict["errors"] and verdict["theorem"] == "OMA.solution", n)
            trace = "'OMA.solution' depends on axioms: [" + ", ".join(AXIOMS) + "]"
            require(trace in verdict["log"].splitlines() and evidence["axioms"] == AXIOMS, n)
        else:
            require(n == 126776 and check["source"] == "batch-check verdict row", n)
            require(digest == check["raw_row_sha256"] and verdict["head"] == land["head"] and verdict["pr"] == n, n)
            require(verdict["reason"] == "kernel accepted; axioms within " + ", ".join(AXIOMS), n)
            require(evidence["allowed"] == AXIOMS and evidence["exact_dependencies"] is None, n)
        if n in later:
            item = later[n]
            require(item["path"] == land["changed_path"] and item["original_blob"] == land["merge_blob"], n)
            require(item["blob_before_replacement"] == land["merge_blob"]
                    and item["direct_replacement_of_original_blob"], n)
            require(item["replacement_head_blob"] == item["replacement_merge_blob"]
                    == item["snapshot_blob"] == land["main_blob"], n)
        counts[check["source"]] += 1
    require(counts == {"check-proof artifact": 71, "batch-check verdict row": 1} and len(later) == 4,
            "Unexpected verdict or replacement count")
    print("72 original heads and merged blobs matched their accepted verdicts.")
    print("71 enumerate the three axioms. One records the standard allowlist.")
    print("68 original blobs persisted at the snapshot. Four later replacements are documented.")


if __name__ == "__main__":
    main()
