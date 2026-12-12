#!/usr/bin/env python3
"""Read-only source/import analysis, with authenticated sample object sizes.

Serialized-object sample extrapolations are scenarios, not memory bounds.
This performs no Lean execution and changes no Git object or reference.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[4]
BASE = "8760d5b203650dc2c82b91daa45cc6aacd47cc30"
REVIEW = ROOT / "verification/erdos128/session-82f0/review"
ARCHIVE = REVIEW / "full-explicit-full-v2-sources.tar.gz"
MANIFEST = REVIEW / "full-explicit-full-v2-archive-manifest.json"
PROFILE = ROOT / "verification/erdos128/session-82f0/shards/receipts/48924275067/timing-and-object-profile.json"
REQUEST = ROOT / "verification/erdos128/session-82f0/shards/requests/sibling-left.json"
ASSEMBLY = "E128Session82f0.FullExplicit.Baseline.Assembly"
RESULT = "E128Session82f0.FullExplicit.Baseline.Result"
CELL = "E128Session82f0.FullExplicit.Baseline.Cell"
GROUP = "E128Session82f0.FullExplicit.Baseline.Branches.Group"


def digest(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def binding(p: Path) -> dict:
    b = p.read_bytes()
    return {"path": str(p.relative_to(ROOT)), "bytes": len(b), "sha256": digest(b)}


def from_git(path: str) -> bytes:
    return subprocess.check_output(["git", "show", BASE + ":" + path], cwd=ROOT)


def main() -> None:
    manifest = json.loads(MANIFEST.read_bytes())
    files = {f["path"]: f for f in manifest["files"]}
    source: dict[str, bytes] = {}
    with tarfile.open(ARCHIVE, "r:gz") as t:
        for member in t:
            assert member.isfile() and member.name in files
            f = files[member.name]
            b = t.extractfile(member).read()
            assert len(b) == f["bytes"] and digest(b) == f["sha256"]
            assert f["module"] not in source
            source[f["module"]] = b
    assert len(source) == len(files) == 1750
    request = json.loads(REQUEST.read_bytes())
    foundation = [f for f in request["modules"] if not f["module"].startswith(CELL)]
    assert len(foundation) == 13
    for f in foundation:
        b = from_git(f["path"])
        assert len(b) == f["bytes"] and digest(b) == f["sha256"]
        assert f["module"] not in source
        source[f["module"]] = b
    for module in ["E128Session82f0.FullTransfer", RESULT]:
        path = "lemmas/" + module.replace(".", "/") + ".lean"
        source[module] = from_git(path)
    imports: dict[str, list[str]] = {}
    for module, b in source.items():
        imports[module] = re.findall(r"(?m)^import\s+([A-Za-z0-9_.]+)\s*$", b.decode())
        assert imports[module], module
    leaves = {m for m in source if m.startswith(CELL)}
    groups = {m for m in source if m.startswith(GROUP)}
    assert len(leaves) == 1694 and len(groups) == 55

    def closure(module: str) -> tuple[set[str], set[str]]:
        own, external = set(), set()
        pending = [module]
        while pending:
            m = pending.pop()
            if m in own or m in external:
                continue
            if m not in source:
                external.add(m)
                continue
            own.add(m)
            pending.extend(imports[m])
        return own, external

    ac, ae = closure(ASSEMBLY)
    rc, rext = closure(RESULT)
    assert len(ac) == 1763 and len(rc) == 1765
    assert ac & leaves == rc & leaves == leaves
    group_records = []
    for m in sorted(groups):
        c, e = closure(m)
        group_records.append({
            "module": m, "direct_import_count": len(imports[m]),
            "transitive_owned_module_count_including_self": len(c),
            "transitive_leaf_count": len(c & leaves),
            "owned_source_bytes_including_transitive_imports": sum(len(source[x]) for x in c),
            "external_import_roots": sorted(e),
        })
    assert max(g["transitive_leaf_count"] for g in group_records) == 64
    assert max(g["transitive_owned_module_count_including_self"] for g in group_records) <= 78

    profile = json.loads(PROFILE.read_bytes())
    left = {m["module"]: m for m in profile["left"]["modules"]}
    right = {m["module"]: m for m in profile["right"]["modules"]}
    common = []
    for f in foundation:
        m = f["module"]
        a, b = left[m], right[m]
        assert a["bytes"] == b["bytes"] and a["sha256"] == b["sha256"]
        assert a["exported_object_bytes_independently_verified"]
        assert b["exported_object_bytes_independently_verified"]
        common.append({"module": m, "bytes": a["bytes"], "sha256": a["sha256"]})
    shared_bytes = sum(m["bytes"] for m in common)
    sample_leaves = [left[CELL + "0028"], right[CELL + "0029"]]
    sample_min = min(m["bytes"] for m in sample_leaves)
    sample_max = max(m["bytes"] for m in sample_leaves)
    parent = profile["final"]["modules"][0]
    assert parent["module"].endswith(".Sibling0028")
    output = {
        "kind": "EXACT_SOURCE_IMPORT_TOPOLOGY_AND_SAMPLE_OBJECT_SCENARIOS_NOT_RAM_BOUNDS",
        "session_id": "sess-20261211-2255-82f0",
        "base_source_commit": BASE,
        "script_sha256": digest(Path(__file__).read_bytes()),
        "inputs": [binding(p) for p in [ARCHIVE, MANIFEST, PROFILE, REQUEST]],
        "source_counts": {"leaf_modules": len(leaves), "group_modules": len(groups),
                          "archive_modules": 1750, "shared_foundation_modules": len(foundation),
                          "all_owned_modules_with_result_and_transfer": len(source)},
        "assembly": {"direct_import_count": len(imports[ASSEMBLY]),
                     "transitive_owned_module_count_including_self": len(ac),
                     "transitive_leaf_count": len(ac & leaves),
                     "external_import_roots": sorted(ae)},
        "result": {"direct_import_count": len(imports[RESULT]),
                   "transitive_owned_module_count_including_self": len(rc),
                   "transitive_leaf_count": len(rc & leaves),
                   "external_import_roots": sorted(rext)},
        "group_max_leaf_count": max(g["transitive_leaf_count"] for g in group_records),
        "groups": group_records,
        "authenticated_shared_objects": common,
        "authenticated_shared_object_bytes": shared_bytes,
        "authenticated_sample_leaf_object_bytes": {m["module"]: m["bytes"] for m in sample_leaves},
        "authenticated_sample_parent_object_bytes": parent["bytes"],
        "serialized_object_scenarios_not_bounds": {
            "1694_leaves_each_sample_min_bytes_plus_foundation": 1694 * sample_min + shared_bytes,
            "1694_leaves_each_sample_max_bytes_plus_foundation": 1694 * sample_max + shared_bytes,
            "64_leaves_each_sample_max_bytes_plus_foundation": 64 * sample_max + shared_bytes,
            "106_leaves_each_sample_max_bytes_plus_foundation": 106 * sample_max + shared_bytes,
            "1693_splits_each_sample_parent_object_bytes": 1693 * parent["bytes"],
        },
        "full_leaf_object_sizes_measured": False,
        "full_group_root_objects_measured": False,
        "peak_rss_recorded": False,
        "runner_ram_recorded": False,
        "lean_acceptance": False,
        "registered_stock_verdict": False,
        "interpretation": [
            "Splitting source into 55 groups limits each group to 64 transitive leaf imports, but does not remove any leaf from the final Assembly or Result import closure.",
            "Each individual shard leaf compilation imports its fixed foundation and itself; the shard's combined independent guard imports all 105 or 106 assigned leaves.",
            "The two observed leaf object sizes are not bounds on the other 1692 leaves and serialized object sizes do not bound resident memory.",
            "Actual completed shard manifests will give the exact serialized source object total before final assembly; final compilation and fresh checking remain required.",
            "No new benchmark, proof command change, timeout increase, or proof source change is implied by this report.",
        ],
    }
    out = REVIEW / "full-explicit-import-topology.json"
    out.write_text(json.dumps(output, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"output": binding(out), "assembly": output["assembly"],
                      "result": output["result"], "shared_object_bytes": shared_bytes,
                      "sample_scenarios": output["serialized_object_scenarios_not_bounds"]}, indent=2))


if __name__ == "__main__":
    main()
