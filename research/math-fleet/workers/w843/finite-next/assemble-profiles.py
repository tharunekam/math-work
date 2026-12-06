"""Rebuild the exact fifteen-profile dual certificate and verify every stored source digest."""
from hashlib import sha256
import json
from pathlib import Path
import sys

base = Path(sys.argv[1]).resolve()
manifest = json.loads((base / "manifest.json").read_bytes())
profiles = []
wanted = [[0, b, c] for b in range(3) for c in range(5)]
if manifest["normalized_profiles"] != len(wanted):
    raise ValueError("invalid profile count")
for record in manifest["profiles"]:
    raw = (base / record["name"]).read_bytes()
    if len(raw) != record["bytes"] or sha256(raw).hexdigest() != record["sha256"]:
        raise ValueError("profile bytes differ: " + record["name"])
    row = json.loads(raw)
    if row["profile"] != record["profile"]:
        raise ValueError("profile identity differs")
    profiles.append(row)
if [row["profile"] for row in profiles] != wanted:
    raise ValueError("all parity-normalized residue assignments are required")
full = {"cutoff": manifest["cutoff"], "length": manifest["length"], "profiles": profiles}
raw = (json.dumps(full, separators=(",", ":")) + "\n").encode()
if sha256(raw).hexdigest() != manifest["combined_certificate_sha256"]:
    raise ValueError("assembled certificate digest differs")
Path(sys.argv[2]).write_bytes(raw)
print(sha256(raw).hexdigest(), sys.argv[2])
