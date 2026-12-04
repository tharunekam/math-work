"""Check the staged verifier inputs and local runtime against pins.json."""

import hashlib
import json
from pathlib import Path
import subprocess


base = Path(__file__).resolve().parent
pins = json.loads((base / "pins.json").read_bytes())
fc = base / "fc"


def require_equal(label, observed, expected):
    if observed != expected:
        raise SystemExit(f"{label} changed: expected {expected}, found {observed}")


def git_blob(path):
    data = path.read_bytes()
    header = f"blob {len(data)}\0".encode()
    return hashlib.sha1(header + data).hexdigest()


def git_head(path):
    return subprocess.check_output(
        ["git", "--no-lazy-fetch", "-C", str(path), "rev-parse", "HEAD"], text=True
    ).strip()


for name, expected in pins["verified_checker_and_data_blobs"].items():
    require_equal(name, git_blob(base / "official" / name), expected)
for name, evidence in pins.get("development_prerequisite_pins", {}).items():
    require_equal(name, git_blob(base / "official" / name), evidence["git_blob"])
require_equal("Lean", subprocess.check_output(["lean", "--version"], text=True).strip(), pins["lean_version"])
require_equal("Formal Conjectures", git_head(fc), pins["fc_commit"])
require_equal("toolchain", (fc / "lean-toolchain").read_text().strip(), pins["fc_toolchain"])
require_equal("Lake manifest", git_blob(fc / "lake-manifest.json"), pins["fc_lake_manifest_git_blob"])
require_equal("configured Lake project", git_blob(fc / "lakefile.toml"), pins["fc_configured_lakefile_git_blob"])
for name, expected in pins["package_revisions"].items():
    require_equal(name, git_head(fc / ".lake" / "packages" / name), expected)
