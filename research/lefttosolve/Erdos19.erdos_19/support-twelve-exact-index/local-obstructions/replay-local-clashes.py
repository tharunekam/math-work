"""Check exact one-line and two-line explanations on every cyclic exclusion."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import json
import os

here = Path(__file__).resolve().parent
prior = here.parent / "cyclic-12-classification"
manifest = json.loads((prior / "exclusions.json").read_text())
report = json.loads((here / "cyclic-local-clashes.json").read_text())
data = "".join(",".join(map(str, row["masks"])) + "\n" for row in manifest)
assert [r["index"] for r in manifest] == [r["index"] for r in report["rows"]]
with TemporaryDirectory() as tmp:
    for program in ("independent-local-clashes", "cyclic-list-hall"):
        binary = Path(tmp) / program
        run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
             here / (program + ".cpp"), "-o", binary], check=True)
        result = run([binary], input=data, capture_output=True, text=True, check=True)
        lines = result.stdout.splitlines()
        assert len(lines) == len(manifest) == 61
        for i, (text, record, original) in enumerate(zip(lines, report["rows"], manifest)):
            a, b = record["emptyColorList"], record["forcedIntersectingPair"]
            assert a + b == original["normalizedRelabelings"] == record["normalizedRelabelings"]
            assert record["shadowMatchings"] == original["shadowMatchings"]
            values = list(map(int, text.split()))
            if program == "independent-local-clashes":
                assert values == [i, a + b, a, b, 0]
            else:
                assert values == [0, record["shadowMatchings"], a+b, a, b] + [0]*10
        print(program, "verified all 61 per-configuration counts", flush=True)
assert sum(r["emptyColorList"] for r in report["rows"]) == report["emptyColorList"] == 4488660
assert sum(r["forcedIntersectingPair"] for r in report["rows"]) == report["forcedIntersectingPair"] == 4140
assert [r["index"] for r in report["rows"] if r["forcedIntersectingPair"]] == [316,350,1032]
