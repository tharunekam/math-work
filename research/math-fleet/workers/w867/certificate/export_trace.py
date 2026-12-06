"""Extract the canonical 1-based LRAT rows and dependencies for the Lean renderer."""
import argparse
import gzip
import json
from pathlib import Path

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("trace", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    steps = []
    base = set()
    known_steps = set()
    with gzip.open(args.trace, "rt") as src:
        for line in src:
            a = list(map(int, line.split()))
            cut = a.index(0, 1)
            hints = a[cut+1:-1]
            assert a[-1] == 0 and hints and all(0 < h < a[0] for h in hints)
            assert all(h <= 35752 or h in known_steps for h in hints)
            known_steps.add(a[0])
            steps.append([a[0], a[1:cut], hints])
            base.update(h for h in hints if h <= 35752)
    assert steps and not steps[-1][1]
    args.output.write_text(json.dumps({"base":sorted(base),"steps":steps},separators=(",",":"))+"\n")
    print("used base",len(base),"steps",len(steps),"hints",sum(len(s[2]) for s in steps))

if __name__ == "__main__":
    main()
