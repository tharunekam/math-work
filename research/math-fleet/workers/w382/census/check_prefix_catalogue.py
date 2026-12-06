"""Certify complete population-22 catalogues for fixed initial masks on the 45-point interval."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import struct
import subprocess
import sys
import time
import zipfile

from native_project import configure
from forward_tables import render_tables

HERE = Path(__file__).resolve().parent
BASE_ARTIFACT = 15965157646
BASE_DIGEST = "7e1b51c71ba007bae97124b08f6c47afb12e0f8843fa8bac0e12b03387493a50"
BASE_SOURCE = "0e6b3cec58c3fe5c21cb514683e83305871aff7c"
build, prior, executable = (Path(value).resolve() for value in sys.argv[1:4])
stock, version, restore = configure(build, prior, executable)
options = ["set_option maxHeartbeats 0", "set_option maxRecDepth 65536"]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_module(name, lines):
    path = build / (name + ".lean")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    stock.kernel(build, name)


def literal_tree(words):
    if not words:
        return ".empty"
    middle = len(words) // 2
    return f"(.node {literal_tree(words[:middle])} {words[middle]} {literal_tree(words[middle+1:])})"


original = subprocess.check_output([
    "gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{BASE_ARTIFACT}/zip",
])
assert digest(original) == BASE_DIGEST
with zipfile.ZipFile(io.BytesIO(original)) as archive:
    by_name = {}
    for entry in archive.namelist():
        if entry.endswith("/"):
            continue
        name = PurePosixPath(entry).name
        if name in by_name:
            raise ValueError("duplicate artifact entry " + name)
        by_name[name] = entry
    receipt = json.loads(archive.read(by_name["catalogue-pilots.receipt.json"]))
    assert receipt["worker"] == BASE_SOURCE and receipt["exit_status"] == 0
    assert receipt["compiler"] == version
    for index in range(1, 25):
        name = f"CatalogueCap{index:02}.lean"
        data = archive.read(by_name[name])
        assert digest(data) == receipt["sources"][name]
        (build / name).write_bytes(data)
    for name in ("CappedSearch", "ForwardCappedSearch", "ForwardCatalogue"):
        data = (HERE / (name + ".lean")).read_bytes()
        assert digest(data) == receipt["sources"][name + ".lean"]

restore("CatalogueCap24")
restore("PrefixCatalogue")
core = stock.audit(build, "AuditPrefixCatalogue", [
    ("PrefixCatalogue", "FourTermInterval.PrefixCatalogue." + name)
    for name in ("mask_append", "bans_sound", "covers")
])
(build / "prefix-catalogue-core.json").write_text(json.dumps({
    "worker": os.environ["GITHUB_SHA"], "compiler": version, "axioms": core, "exit_status": 0,
}, indent=2) + "\n")

plan_path = Path(sys.argv[4]).resolve() if len(sys.argv) > 4 else HERE / "prefix22-pilots.json"
plan = json.loads(plan_path.read_bytes())
if len(sys.argv) > 5:
    take = int(sys.argv[5])
    assert 1 <= take <= len(plan["parts"])
    plan = dict(plan, parts=plan["parts"][:take])
    plan["profiles"] = sum(row["profiles"] for row in plan["parts"])
data = (HERE / "population22.u64le").read_bytes()
assert len(data) == 8 * 265779 and digest(data) == plan["ordered_catalogue_sha256"]
assert plan["width"] == 45 and plan["population"] == 22 and plan["depth"] == 21
parts = {row["prefix"]: row for row in plan["parts"]}
assert len(parts) == len(plan["parts"])
groups = {key: [] for key in parts}
previous = -1
for word, in struct.iter_unpack("<Q", data):
    assert previous < word < 2**45 and word.bit_count() == 22
    previous = word
    prefix = word % (2**21)
    if prefix in groups:
        groups[prefix].append(word)
for prefix, subset in groups.items():
    assert len(subset) == parts[prefix]["profiles"]
    assert digest(b"".join(struct.pack("<Q", word) for word in subset)) == parts[prefix]["ordered_sha256"]

# No suffix of a 21-site prefix in the 45-site board exceeds 24 positions.
# The larger entries use count_le and preserve the literal fast-lookup interface.
caps = json.loads((HERE / "maxima-through-45.json").read_bytes())["caps"][:25]
lines = ["import PrefixCatalogue", "import CatalogueCap24", "",
         "namespace FourTermInterval.Capped.Prefix22Data", *options, ""]
for width in range(25, 45):
    caps.append(width)
    old = "FourTermInterval.Capped.CatalogueCap24.all" if width == 25 else f"valid{width-1}"
    lines += [f"theorem valid{width} : CapsValid {caps} :=",
              f"  extend {old} (fun selection _ => count_le selection 0 {width})", ""]
lines += render_tables(45, caps)
lines += ["end FourTermInterval.Capped.Prefix22Data"]
write_module("Prefix22Data", lines)

def verify(prefix):
    row, words = parts[prefix], groups[prefix]
    depth, width, needed = row["depth"], row["width"], row["needed"]
    module = f"Prefix22Case{prefix:07}"
    namespace = "FourTermInterval.Capped." + module
    started = time.monotonic()
    lines = ["import Prefix22Data", "", f"namespace {namespace}",
             "open FourTermInterval.Extrema FourTermInterval.Capped.Prefix22Data", *options, "",
             "def catalogue : ForwardCatalogue.MaskSet :=", "  " + literal_tree(words), "",
             f"def words : List Nat := {words}", "",
             "theorem aligned : catalogue.words = words := by decide +kernel", "",
             "private theorem ground :",
             "    ForwardCatalogue.classify fastCap (fun word => catalogue.contains word)",
             f"      rows {width-depth} {depth} {prefix} {row['initial_banned']} {prefix} {needed} = true := by",
             "  decide +kernel", "",
             f"theorem complete (selection : Nat → Bool) (free : Free selection {width})",
             f"    (initial : mask selection 0 {depth} = {prefix}) (size : count selection 0 {width} = 22) :",
             f"    mask selection 0 {width} ∈ words := by",
             "  rw [← aligned]",
             f"  apply PrefixCatalogue.covers (remaining := {width-depth}) (needed := {needed}) valid44 rows",
             "    catalogue (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ free initial size",
             "  rw [← funext fastCap_eq]",
             f"  have banned : PrefixCatalogue.bans rows {prefix} {depth} = {row['initial_banned']} := by",
             "    decide +kernel",
             "  rw [banned]",
             "  exact ground", "", f"end {namespace}"]
    write_module(module, lines)
    exports = stock.audit(build, "Audit" + module, [(module, namespace + "." + name)
        for name in ("aligned", "complete")])
    item = {"prefix": prefix, "profiles": len(words), "ordered_sha256": row["ordered_sha256"],
            "compiler": version, "axioms": exports, "seconds": time.monotonic() - started,
            "source_sha256": digest((build / (module + ".lean")).read_bytes()), "exit_status": 0}
    (build / (module + ".receipt.json")).write_text(json.dumps(item, indent=2) + "\n")
    print(json.dumps(item), flush=True)
    return item


with ThreadPoolExecutor(max_workers=2) as pool:
    records = list(pool.map(verify, parts))
assert sum(x["profiles"] for x in records) == plan["profiles"]
complete = {"worker": os.environ["GITHUB_SHA"], "compiler": version,
            "base_run": 47596844432, "base_zip_sha256": BASE_DIGEST,
            "catalogue_sha256": plan["ordered_catalogue_sha256"], "core_axioms": core,
            "profiles": plan["profiles"], "parts": records, "exit_status": 0,
            "scope": "Every population-22 free completion in the indicated 21-position prefix classes.",
            "all_population_22": False}
(build / "prefix22-complete.json").write_text(json.dumps(complete, indent=2) + "\n")
print(json.dumps(complete, indent=2), flush=True)
