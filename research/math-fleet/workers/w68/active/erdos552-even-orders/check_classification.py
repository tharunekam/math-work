"""Check all degree-four and binary-field declarations and retain each diagnostic."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

workspace = Path(os.environ["GITHUB_WORKSPACE"])
formal = workspace / "formal"
packet = workspace / "evidence" / os.environ["PACKET"]
prior = workspace / "prior" / os.environ["PRIOR"]
out = workspace / "results"
out.mkdir(exist_ok=True)
report = {key.lower(): os.environ[key] for key in
          ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "UPSTREAM", "FORMAL", "MATHLIB", "LEAN_COMMIT")}
report.update(accepted=False, modules={}, commands=[])
allowed = {"propext", "Classical.choice", "Quot.sound"}
regular = "W68RegularOrder."
bands = "W68BinaryBands."
switch = "W68BinarySwitch."
host = "W68AffineHost."
modules = [
    ("W18Counting", prior / "W18Counting.lean", [], []),
    ("OrderDefinition", packet / "regular/OrderDefinition.lean", [], [regular + "hasOrder_zero"]),
    ("OrderAddition", packet / "regular/OrderAddition.lean", ["OrderDefinition"],
     [regular + "hasOrder_add", regular + "hasOrder_of_band"]),
    ("Certificate", packet / "regular/Certificate.lean", ["OrderDefinition"], [regular + "hasOrder_of_validRows"]),
    ("FourNecessary", packet / "regular/FourNecessary.lean", ["OrderDefinition", "W18Counting"],
     [regular + "four_edge_triangle", regular + "four_locally_linear", regular + "four_necessary"]),
]
for lo in (15, 20, 25):
    name = "FourRows" + str(lo)
    modules.append((name, packet / "regular" / (name + ".lean"), ["Certificate"],
                    [regular + "hasOrder_four_" + str(n) for n in range(lo, lo + 5)]))
modules.extend([
    ("FourClassification", packet / "regular/FourClassification.lean",
     ["FourNecessary", "OrderAddition", "FourRows15", "FourRows20", "FourRows25"],
     [regular + "four_iff", regular + "four_covers_registered_band"]),
    ("BinaryBands", packet / "BinaryBands.lean", [],
     [bands + n for n in ["lower_gap", "subset_interval", "arbitrarily_large_covered_bands"]]),
    ("AffineHost", packet / "construction/AffineHost.lean", [],
     [host + n for n in ["inc_symmetric", "incidence_rectangle", "common_neighbor_unique",
                         "c4_free_of_map", "host_c4_free"]]),
    ("BinarySwitch", packet / "construction/BinarySwitch.lean", ["AffineHost"],
     [switch + n for n in ["partner_add_one", "partner_involutive", "partner_product", "partner_fixed",
                           "switch_incidence", "degree_new", "degree_old", "augment_regular", "augment_c4_free"]]),
])


def save():
    (out / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")


def record(label, argv):
    p = subprocess.run(argv, cwd=formal, capture_output=True)
    for stream in ("stdout", "stderr"):
        (out / (label + "." + stream)).write_bytes(getattr(p, stream))
    report["commands"].append({"label": label, "argv": argv, "cwd": str(formal), "exit": p.returncode,
                               "stdout": label + ".stdout", "stderr": label + ".stderr"})
    save()
    sys.stdout.buffer.write(p.stdout)
    sys.stderr.buffer.write(p.stderr)
    return p


def audit(name, declarations):
    review = "Audit" + name
    (formal / (review + ".lean")).write_text("import " + name + "\n\n" +
        "".join("#print axioms " + decl + "\n" for decl in declarations))
    check = record(review, ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", review + ".lean"])
    check.check_returncode()
    output = check.stdout.decode()
    axioms = {}
    for decl in declarations:
        pattern = re.escape("'" + decl + "'") + r" (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
        matches = list(re.finditer(pattern, output))
        if len(matches) != 1:
            raise ValueError("Missing or ambiguous declaration audit: " + decl)
        deps = {t.strip() for t in (matches[0].group(1) or "").split(",") if t.strip()}
        if not deps <= allowed:
            raise ValueError(f"{decl}: {sorted(deps - allowed)}")
        axioms[decl] = sorted(deps)
    return axioms


def main(specs=None, source_pins=None, formal_modules=None):
    if specs is None:
        specs = modules
    if source_pins is None:
        source_pins = {"W18Counting": "008f73a0ef3c10597af0558afbf8205ce286ae2f"}
    if formal_modules is None:
        formal_modules = ["FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey"]
    version = record("version", ["lean", "--version"])
    version.check_returncode()
    report["lean_version"] = version.stdout.decode().strip()
    if report["lean_commit"] not in report["lean_version"]:
        raise ValueError("Compiler commit mismatch")
    imports = record("formal-imports", ["lake", "build", *formal_modules])
    library = formal / ".lake/build/lib/lean"
    library.mkdir(parents=True, exist_ok=True)
    for name, path, deps, declarations in specs:
        raw = path.read_bytes()
        meta = {"source": str(path.relative_to(workspace)), "sha256": hashlib.sha256(raw).hexdigest(),
                "git_blob": hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest(), "status": "pending"}
        report["modules"][name] = meta
        bad = [dep for dep in deps if report["modules"][dep]["status"] != "accepted"]
        if name in {"AffineHost", "W18Bridge", "W18Sidon"} and imports.returncode != 0:
            bad.append("formal-imports")
        if bad:
            meta.update(status="blocked", prerequisites=bad)
            save()
            continue
        try:
            flags = ["-DautoImplicit=false"]
            if name in source_pins:
                if meta["git_blob"] != source_pins[name]:
                    raise ValueError("Pinned source differs: " + name)
            if not name.startswith("W18"):
                if re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide)\b", raw):
                    raise ValueError("Unapproved token in " + name)
                flags.append("-DwarningAsError=true")
            shutil.copyfile(path, formal / (name + ".lean"))
            result = record(name, ["lake", "env", "lean", *flags, "-o", str(library / (name + ".olean")), name + ".lean"])
            result.check_returncode()
            if declarations:
                meta["axioms"] = audit(name, declarations)
            meta["status"] = "accepted"
        except Exception as error:
            meta.update(status="failed", error=str(error))
        save()
    report["accepted"] = all(meta["status"] == "accepted" for meta in report["modules"].values())
    save()
    if not report["accepted"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
