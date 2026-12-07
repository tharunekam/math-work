"""Render the integer transfer certificate as a standalone Lean module."""
from pathlib import Path
import json

from verify_language import verify

HERE = Path(__file__).resolve().parent


def array(items):
    return "#[" + ", ".join(map(str, items)) + "]"


def render():
    rows, history, defect, receipt = verify()
    spec = json.loads((HERE / "recurrence.json").read_text())
    data = [
        "import Mathlib", "", "namespace W9061561.SuffixCounts", "",
        "set_option maxHeartbeats 16000000", "set_option maxRecDepth 30000", "",
        "private def edges : Array (Array ℕ) := #[",
        ",\n".join("  " + array(row) for row in rows) + "]", "",
        "private def samples : Array (Array ℤ) := #[",
        ",\n".join("  " + array(row) for row in history[:29]) + "]", "",
        "private def coefficients : Array ℤ := " + array(reversed(spec["denominator"])),
        "private def fixedPoint : Array ℤ := " + array(defect),
        "private def positiveVector : Array ℤ := " + array(history[120]), "",
    ]
    body = (HERE / "SuffixCounts.lean.in").read_text()
    for name in ("scale", "lo", "hi"):
        body = body.replace("@" + name + "@", str(spec[name]))
    return "\n".join(data) + body


if __name__ == "__main__":
    (HERE / "SuffixCounts.lean").write_text(render())
