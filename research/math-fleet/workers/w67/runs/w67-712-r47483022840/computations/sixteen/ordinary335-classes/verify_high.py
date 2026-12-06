"""Rebuild the 274- and 275-edge parent portions of the 335-extremizer census."""
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
INPUTS = HERE.parent / "ordinary336-exclusion"
CATALOG = HERE.parent.parent / "uniform-sixteen" / "markstrom-335.gz"


def execute(argv):
    return subprocess.run(argv, check=True, capture_output=True, text=True).stdout


def verify():
    expected = json.loads((HERE / "high-parents.json").read_text())
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        binary = root / "enumerate"
        execute(["cc", "-O3", "-o", binary, INPUTS / "enumerate.c", INPUTS / "emit.c"])
        outputs = []
        for old in (274, 275):
            target = root / f"high{old}.words"
            inputs = INPUTS / f"ordinary{old}.txt"
            report = execute([binary, "15", "335", str(2**64-1), inputs, "-", target]).strip()
            if report != expected["commands"][str(old)]:
                raise ValueError(report)
            outputs.append(target)
        mapped = json.loads(execute(["node", HERE / "map.cjs", INPUTS / "source.cjs", CATALOG, *outputs]))
        if mapped != expected["maps"]:
            raise ValueError("The child counts or explicit map hashes changed")
        represented = sum(any(counts) for counts in zip(*(m["counts"] for m in mapped)))
        assert represented == 610
        print(json.dumps({"labelled_children":sum(m["children"] for m in mapped),
                          "ordinary_classes":represented,"maximum_deletion_sizes":[274,275]}))


if __name__ == "__main__":
    verify()
