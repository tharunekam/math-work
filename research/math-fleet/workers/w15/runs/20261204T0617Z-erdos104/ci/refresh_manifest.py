#!/usr/bin/env python3
"""Refresh only the nine reviewed source hashes after deliberate source edits."""
import argparse
import json
from pathlib import Path
import verify

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true", help="Check the manifest without writing.")
args = parser.parse_args()
run = Path(__file__).resolve().parent.parent
path = run / "ci/manifest.json"
expected = json.dumps(verify.manifest_for(run), indent=2) + "\n"
current = path.read_text() if path.exists() else ""
if args.check:
    if current != expected:
        raise SystemExit("Manifest differs from current helper sources; review changes and refresh it.")
    print("Manifest matches all nine reviewed source files.")
elif current == expected:
    print("Manifest already matches; no file changed.")
else:
    path.write_text(expected)
    print("Refreshed hashes for exactly: " + ", ".join(verify.DECLARATIONS))

