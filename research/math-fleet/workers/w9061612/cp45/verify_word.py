"""Continue the CP40 unary cases on marked sites 0,1,4 with the CP43 verifier.

Usage: python3 verify_word.py WORD CP40_RESULTS AUDIT_256 CP43_VERIFIER
The two word values select independent immutable CP40 input rows.
"""
import hashlib
import importlib.util
import json
import sys
from pathlib import Path


def import_path(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main():
    word = sys.argv[1]
    results, audit_path, verifier_path = map(Path, sys.argv[2:])
    counts = {"0110100110110": 12, "0220200220220": 1}
    assert word in counts
    assert hashlib.sha256(verifier_path.read_bytes()).hexdigest() == "a7550a02cf6f7f329a2c6c0120f62688e0d3cd267ce8f6764fd9a367ebf19ebf"
    verifier = import_path("w9061612_cp43", verifier_path)
    verifier.read_blob(audit_path, verifier.AUDIT_BLOB)
    raw = verifier.read_blob(results, verifier.RESULTS_BLOB)
    audit = import_path("w05_audit", audit_path)
    row, = [r for r in json.loads(raw) if r["word"] == word and r["J"] == [0, 1, 4] and r["mask"] == 19]
    assert row["process_exit_code"] == 0 and row["path_crosscheck"]
    assert len(row["survivors"]) == counts[word]
    model = verifier.SixAnchors(row, audit)
    output = []
    for ranks in row["survivors"]:
        # Known squared distances have the same five polynomials for both
        # words. Rank order alone bounds t, including for the second label.
        assert ranks[1] < ranks[2] < ranks[4] < ranks[3] < ranks[0]
        live, stages = model.enumerate(ranks)
        record = {"ranks": ranks, "stages": stages}
        if word == "0110100110110" and tuple(ranks) == verifier.EXPECTED_REMAINDER:
            assert len(live) == 1
            patterns, matrix, roots = live[0]
            record["sole_surviving_pattern"] = ["".join(map(str, p)) for p in patterns]
            record["extension_certificate"] = verifier.external_signatures(model, matrix, roots, ranks)
        else:
            assert not live
        record["excluded_for_18_sites"] = True
        output.append(record)
        verifier.determinant.cache_clear()
    print(json.dumps({"word": word, "marked": row["J"], "anchors": verifier.ANCHORS,
                      "assignments": output}, indent=2))


if __name__ == "__main__":
    main()
