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
use_reflection = manifest.get("odd_reflection", False)
if use_reflection:
    length = manifest["length"]
    if length % 2 or not 5 <= manifest["cutoff"] <= length:
        raise ValueError("invalid odd reflection parameters")

    def partner(profile):
        _, b, c = profile
        return [0, (length - b) % 3, (length - c) % 5]

    def reflect_tree(node):
        if "prime" in node:
            p, children = node["prime"], node["children"]
            if not 2 <= p <= length or len(children) != p:
                raise ValueError("invalid residue split")
            return {"prime": p, "children": [reflect_tree(children[(length - r) % p]) for r in range(p)]}
        if node["type"] != "weights" or any(n <= 0 or n >= length or n % 2 != 1 for n, _ in node["sites"]):
            raise ValueError("invalid odd support")
        return {"type": "weights", "sites": sorted([length - n, w] for n, w in node["sites"])}

    representatives = [profile for profile in wanted if profile <= partner(profile)]
    if len(representatives) != 8 or [row["profile"] for row in profiles] != representatives:
        raise ValueError("all eight odd-reflection representatives are required")
    profiles.extend({"profile": partner(row["profile"]), "tree": reflect_tree(row["tree"])}
                    for row in profiles.copy() if row["profile"] != partner(row["profile"]))
    profiles.sort(key=lambda row: row["profile"])
if [row["profile"] for row in profiles] != wanted:
    raise ValueError("all parity-normalized residue assignments are required")
full = {"cutoff": manifest["cutoff"], "length": manifest["length"], "profiles": profiles}
if use_reflection:
    full["odd_reflection"] = True
raw = (json.dumps(full, separators=(",", ":")) + "\n").encode()
if sha256(raw).hexdigest() != manifest["combined_certificate_sha256"]:
    raise ValueError("assembled certificate digest differs")
Path(sys.argv[2]).write_bytes(raw)
print(sha256(raw).hexdigest(), sys.argv[2])
