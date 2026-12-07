"""Emit a Mathlib-independent Lean kernel audit for the 31-state decimal language."""
import json
from pathlib import Path
from verify_language import verify

ROOT = Path(__file__).resolve().parent


def render():
    matrix, rows, defect, _ = verify()
    spec = json.loads((ROOT/"recurrence.json").read_bytes())
    def arr(v):
        return "#[" + ", ".join(map(str,v)) + "]"
    data = [
        "import Init", "", "namespace W9061561.CoreSuffixCertificate", "",
        "set_option maxRecDepth 32768", "set_option maxHeartbeats 18000000", "",
        "private def edges : Array (Array Nat) := #[", ",\n".join("  "+arr(v) for v in matrix)+"]", "",
        "private def table : Array (Array Int) := #[", ",\n".join("  "+arr(v) for v in rows[:29])+"]", "",
        "private def coeff : Array Int := " + arr(reversed(spec["denominator"])),
        "private def defect : Array Int := " + arr(defect),
        "private def perron : Array Int := " + arr(rows[120]), "",
    ]
    body = (ROOT/"CoreSuffixCertificate.lean.in").read_text()
    for k in ("scale","lo","hi"):
        body=body.replace("@"+k+"@",spec[k])
    return "\n".join(data)+body


if __name__=="__main__":
    (ROOT/"CoreSuffixCertificate.lean").write_text(render())
