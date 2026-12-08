"""Verify the committed evidence, the reported bounds, and rejection of a damaged witness."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE / "certificates"
BOUNDS = [
    ("9/25", Fraction(27, 800), "4a29acbce3c878b2639247d74f524a6678cf14c1810b1fa2f82fe6fded0ceea9"),
    ("3/8", Fraction(5, 128), "54d30af4608a5ecf54bafb59b49d6437fe50923ae52e4da0229073f38615b845"),
]


def run(alpha, path):
    command = [sys.executable, "-E", "-s", "check.py", "--mask", "16383", "--heavy", "0,1,2,3,4,5,6,7",
               "--order", "8,9", "--order", "8,11", "--order", "8,12",
               "--alpha", alpha, "--certificate", str(path)]
    return subprocess.run(command, cwd=HERE, text=True, capture_output=True)


for alpha, bound, digest in BOUNDS:
    stem = alpha.replace("/", "-")
    source = EVIDENCE / ("certificate-" + stem + ".json")
    data = source.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError("certificate digest mismatch")
    replay = run(alpha, source)
    if replay.returncode:
        raise ValueError(replay.stderr)
    report = json.loads(replay.stdout)
    saving = min(Fraction(row["uniform_saving"]) for row in report["leaves"])
    upper = Fraction(1, 25) - saving
    report["uniform_ordered_energy_upper"] = str(upper)
    receipt = json.loads((EVIDENCE / ("receipt-" + stem + ".json")).read_bytes())
    if report != receipt or upper > bound or saving <= 0:
        raise ValueError("exact upper bound or receipt mismatch")
    corrupt = json.loads(data)
    leaf = corrupt["tree"]
    while leaf[0] == "b":
        leaf = leaf[3]
    leaf[1][1][0][2] = "-1"
    with tempfile.TemporaryDirectory() as temporary:
        bad = Path(temporary) / "damaged.json"
        bad.write_text(json.dumps(corrupt))
        rejected = run(alpha, bad)
        if rejected.returncode == 0 or "invalid witness" not in rejected.stderr:
            raise ValueError("expected rejection of a negative witness weight")
    print(f"alpha {alpha}, {len(report['leaves'])} leaves, energy at most {bound}; damaged witness rejected")
