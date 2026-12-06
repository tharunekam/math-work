"""Regenerate the 220 -> 273 -> 335 stratum and verify each isomorphism."""
import json
from pathlib import Path
import tempfile

from verify_high import CATALOG, HERE, INPUTS, execute


def verify():
    checks = json.loads((HERE / "via220.json").read_text())
    high = json.loads((HERE / "high-parents.json").read_text())
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        binary = root / "enumerate"
        execute(["cc", "-O3", "-o", binary, INPUTS / "enumerate.c", INPUTS / "emit.c"])

        def extend(n, target, inputs, filename):
            output = root / filename
            report = execute([binary, str(n), str(target), str(2**64-1), inputs, "-", output]).strip()
            if report != checks["extensions"][str(n)]:
                raise ValueError(report)
            return output

        raw = extend(14, 273, INPUTS / "ordinary220.txt", "via220.words")
        catalogue = root / "E273via220.txt"
        quotient = json.loads(execute(["node", HERE / "quotient.cjs", INPUTS / "source.cjs",
                                       "15","273",catalogue,raw]))
        if quotient != checks["quotient"]:
            raise ValueError("The 15-vertex quotient changed")
        words = extend(15,335,catalogue,"E335via220.words")
        result = json.loads(execute(["node", HERE / "map.cjs", INPUTS / "source.cjs",CATALOG,words]))
        if result != checks["maps"]:
            raise ValueError("The 16-vertex explicit maps changed")
        buckets = [m["counts"] for m in high["maps"] + result]
        assert all(any(col) for col in zip(*buckets))
        print(json.dumps({"via_220_and_273":result[0]["represented"],
                          "generated_reference_classes_across_three_strata":958}))


if __name__ == "__main__":
    verify()
