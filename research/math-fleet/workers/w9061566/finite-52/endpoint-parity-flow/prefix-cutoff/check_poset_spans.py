"""Replay all 53 spacing certificates after independently enumerating seven end sums."""
import json
import subprocess
import sys
from pathlib import Path

from check_spans import check

ROOT = Path(__file__).resolve().parent

if __name__ == "__main__":
    poset = json.loads(subprocess.check_output([sys.executable,str(ROOT/"endpoint-poset.py")]))
    assert poset[-1]["sums"]==7 and poset[-1]["minimum_loss"]==56
    rows=json.loads((ROOT/"poset-all-sizes.json").read_text())
    assert [r["points"] for r in rows]==list(range(2,55))
    print(json.dumps([check(r,112 if r["points"]>=8 else min(88,16*r["points"])) for r in rows], indent=2))
