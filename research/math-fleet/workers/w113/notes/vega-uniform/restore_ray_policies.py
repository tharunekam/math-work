"""Authenticate original policy objects, then check every missing node against the current kernel."""
import hashlib
import io
import json
import lzma
from pathlib import Path
import re
import shutil
import tarfile

from build_ray_policy_shards import emit
from check_ray_policy_shards import verify


def sha(data):
    return hashlib.sha256(data).hexdigest()


def restore_pivot(originals, work, pivot, index_sha, steps):
    prefix = f"RayP{pivot:02d}"
    directory = originals / f"pivot{pivot:02d}"
    raw_index = (directory / "verified.json").read_bytes()
    assert sha(raw_index) == index_sha
    index = json.loads(raw_index)
    assert index["pivot"] == pivot and index["policies"] == 4096 and index["axioms"] == []
    pieces = []
    for i, part in enumerate(index["parts"]):
        assert part["name"] == f"originals.tar.xz.{i:02d}"
        data = (directory / part["name"]).read_bytes()
        assert len(data) == part["bytes"] and sha(data) == part["sha256"]
        pieces.append(data)
    compressed = b"".join(pieces)
    assert len(compressed) == index["bundle_size"] and sha(compressed) == index["bundle_sha256"]

    names = emit(pivot, work, depth=4, chunk=16)
    module_set = {"RayPolicySteps", *names}
    expected_members = {n + suffix for n in module_set for suffix in (".lean", ".olean", ".log", ".json")}
    accepted = prefix + "-accepted.json"
    expected_members.add(accepted)
    with tarfile.open(fileobj=io.BytesIO(lzma.decompress(compressed)), mode="r:") as tar:
        items = tar.getmembers()
        assert len(items) == len(expected_members) and {m.name for m in items} == expected_members
        assert all(m.isfile() for m in items)
        def content(name):
            return tar.extractfile(name).read()
        record = json.loads(content(accepted))
        assert set(record["modules"]) == set(names)
        assert record["theorem"] == f"VegaRayPolicies.pivot{pivot}" and record["axioms"] == []
        assert record["pivot"] == pivot and record["native_exit"] == 0 and record["certified_policy_count"] == 4096
        assert record["object_sha256"] == index["root_object"] and record["binding"]["compiler"] == index["compiler"]
        states = {n: json.loads(content(n + ".json")) for n in module_set}
        assert all(record["modules"][n] == states[n] for n in names)
        assert record["step_object"] == states["RayPolicySteps"]["object_sha256"]
        assert record["object_sha256"] == states[prefix]["object_sha256"]
        for n, result in states.items():
            source = content(n + ".lean")
            original = steps.read_bytes() if n == "RayPolicySteps" else (work / (n + ".lean")).read_bytes()
            assert source == original and sha(source) == result["source_sha256"]
            assert result["native_exit"] == 0 and result["binding"] == record["binding"]
            imports = re.findall(rb"^import (\w+)$", source, re.M)
            incoming = {}
            for item in imports:
                dep = item.decode()
                incoming[dep] = record["binding"]["kernel_object"] if dep == "RayPolicyKernel" else states[dep]["object_sha256"]
            bound_deps = result.get("dependency_objects")
            if bound_deps is None:
                assert set(incoming) == {"RayPolicyKernel"}
            else:
                assert bound_deps == incoming
            for suffix, key in [(".log", "log_sha256"), (".olean", "object_sha256")]:
                raw = content(n + suffix)
                assert sha(raw) == result[key], n + suffix
                (work / (n + suffix)).write_bytes(raw)
            (work / (n + ".json")).write_bytes(content(n + ".json"))
        assert f"'VegaRayPolicies.pivot{pivot}' does not depend on any axioms" in content(prefix + ".log").decode()
        # Re-elaborate every pivot root when combining the archive with a freshly checked graph.
        (work / (prefix + ".json")).unlink()
    return {"original_index_sha256": index_sha, "original_bundle_sha256": sha(compressed),
            "source_bound_modules": len(names), "original_root_sha256": index["root_object"]}


def complete(here, formal, out, env, approved_indices, guard_object):
    generated = out / "policy-shards"
    generated.mkdir()
    originals = here / "cycle-envelope/original-ray/native"
    ledger = {}
    for p, index in sorted(approved_indices.items()):
        pivot = int(p)
        assert 0 <= pivot < 13 and p == str(pivot)
        ledger[p] = restore_pivot(originals, generated, pivot, index, here / "RayPolicySteps.lean")
    lean = shutil.which("lean", path=env.get("PATH"))
    assert lean
    verify(lean, generated, formal, list(range(13)), 2, 4, 16, expected_guard=guard_object, env_base=env)
    results = []
    for p in range(13):
        name = f"RayP{p:02d}"
        rec = json.loads((generated / (name + "-accepted.json")).read_bytes())
        assert rec["pivot"] == p and rec["native_exit"] == 0 and rec["certified_policy_count"] == 4096
        assert rec["axioms"] == [] and sha((generated / (name + ".olean")).read_bytes()) == rec["object_sha256"]
        results.append({"pivot": p, "root_object_sha256": rec["object_sha256"], "module_count": len(rec["modules"])})
    for obj in generated.glob("*.olean"):
        shutil.copyfile(obj, formal / obj.name)
    result = {"original_archives": ledger, "current_root_checks": results, "policy_count": 53248,
              "registered_primitive_object": guard_object}
    (out / "complete-policy-inputs.json").write_text(json.dumps(result, indent=2) + "\n")
    return result
