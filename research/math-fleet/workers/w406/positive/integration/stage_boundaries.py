"""Join exact archived boundary sources to the W406 registered forest source graph."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import tarfile
import zipfile

from priority_evidence import SOURCE as PRIORITY_SOURCE, check_root
from make_zero_transport import CORE_SHA256, git_blob
from stage_registered import digest, graph, put

HERE = Path(__file__).resolve().parent
FRONTIER = HERE.parent.parent / "zero/frontier"
OLD_CORE = "323c394976efd57987018dcc08b23a44508a524d9f4fa817657d46cb2d5e7e85"
CUTS = "9e710b99cd2c00e0806242fda00153ad924b4e9e471878e91abb5f38682a4c3b"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOW = {"propext", "Quot.sound", "Classical.choice"}
KNOWN = {
    "small": (15954140867, "280cd1b3006d5f2709e6ab274d121870f33656cbd6a7bb330b67beb09a5b9c06",
              "5a3ba54c1a46d55338b4d8c8529698075f617670"),
    "adaptive": (15957407279, "a672b8360c8296b669a276ffb04b9fd2e8ebcb4026176ebcecd2e1f03ee2c700",
                 "6fc6a2c17026dbce7144d765a60d3b10d5becef2"),
    "pilot": (15961280586, "b6ee30ef60304a8568c94cae318e990ca6c1b5bd5329e5e929db7ea190fbf2f5",
              "4bd7b34689cbbd956fa6ef7d408059c70ad18445"),
}
ROOT_NAME = re.compile(r"MathFleet/W406/Certified/Boundary(\d{4})(?:(?:Chunk|Block)\d+)?\.lean")


def file_digest(path):
    with path.open("rb") as contents:
        return hashlib.file_digest(contents, "sha256").hexdigest()


def audit_axioms(text, theorem):
    escaped = re.escape("'" + theorem + "'")
    if re.search(escaped + r" does not depend on any axioms", text):
        return []
    found = re.search(escaped + r" depends on axioms: \[([^\]]*)\]", text)
    if not found:
        raise ValueError("Missing actual axiom report for " + theorem)
    names = {name.strip() for name in found[1].split(",") if name.strip()}
    if not names <= ALLOW:
        raise ValueError("Unexpected axiom report " + str(sorted(names)))
    return sorted(names)


def digest_lines(data):
    result = {}
    for line in data.decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  native/(MathFleet/[A-Za-z0-9_/]+\.lean)", line)
        if not match or match[2] in result:
            raise ValueError("Invalid source hash line " + line)
        result[match[2]] = match[1]
    return result


def inspect_archive(root, spec, cache_root, profile):
    kind = spec["kind"]
    pinned = KNOWN.get(kind)
    if pinned is None and kind not in {"reflection", "priority"}:
        raise ValueError("Unknown boundary archive kind")
    identity = (spec["artifact_id"], spec["sha256"], spec["source_commit"])
    if pinned is not None and identity != pinned:
        raise ValueError("Archive does not match the original native receipt")
    if kind == "reflection" and spec["source_commit"] != "23307f8a60e05ceb8b28e91917fa3fc503b493ca":
        raise ValueError("The 110-root matrix has a different renderer pin")
    if kind == "priority" and spec["source_commit"] != PRIORITY_SOURCE:
        raise ValueError("Unknown priority root source revision")
    archive_path = Path(spec["zip"])
    if file_digest(archive_path) != spec["sha256"]:
        raise ValueError("Published artifact digest mismatch")
    record = {"kind": kind, "artifact_id": spec["artifact_id"], "sha256": spec["sha256"],
              "source_commit": spec["source_commit"], "sources": {}, "cached_oleans": {}}
    is_reflected = kind in {"pilot", "reflection", "priority"}
    cached = cache_root / str(spec["artifact_id"]) if cache_root and is_reflected else None
    with zipfile.ZipFile(archive_path) as archive:
        if kind == "priority":
            receipt = json.loads(archive.read("receipt.json"))
            row, hashes = check_root(receipt)
            lean = receipt["lean_version"]
            trees = json.loads(archive.read("trees.json").decode("utf-8-sig"))
            if trees != [receipt["source_manifest"]["priority_root"]]:
                raise ValueError("Priority archive and compiled tree inventory differ")
            ids = {row["root"]}
            expected = profile[row["root"]]
            if (trees[0]["nodes"], trees[0]["terminal"]) != (expected["actual"], expected["terminal"]):
                raise ValueError("Priority tree differs from the full frontier profile")
            record.update(roots=[row["root"]], axiom_reports={row["root"]: row["axioms"]},
                          trees=trees, native_run=row["run"])
        else:
            if archive.read("source-commit").decode().strip() != spec["source_commit"]:
                raise ValueError("Source commit in the native archive does not match")
            lean = archive.read("lean-version.txt").decode()
            if "version 4.33.1," not in lean or LEAN_COMMIT not in lean:
                raise ValueError("Unexpected Lean release " + lean)
            hashes = digest_lines(archive.read("files.sha256" if is_reflected else "source.sha256"))
        record["lean_version"] = lean.strip()
        if kind in {"pilot", "reflection"}:
            if archive.read("exit").strip() != b"0":
                raise ValueError("Reflection archive has no successful native exit")
            trees = json.loads(archive.read("trees.json"))
            ids = {int(row["index"]) for row in trees}
            if not ids or len(ids) != len(trees) or not ids <= profile.keys():
                raise ValueError("Unexpected reflected root inventory")
            for row in trees:
                expected = profile[row["index"]]
                if (row["nodes"], row["terminal"]) != (expected["actual"], expected["terminal"]):
                    raise ValueError("The archived tree disagrees with its checked inventory")
            if kind == "pilot":
                if ids != {1167, 3107, 4492}:
                    raise ValueError("Unexpected pilot roots")
                stdout = archive.read("lean.log").decode()
                reports = {i: audit_axioms(stdout, f"MathFleet.W406.Certified.Boundary{i:04d}") for i in ids}
            else:
                verified = json.loads(archive.read("verified-roots.json"))
                if {x["root"] for x in verified} != ids or len(verified) != len(ids):
                    raise ValueError("The matrix job did not check all declared roots")
                reports = {}
                for row in verified:
                    name = f"Boundary{row['root']:04d}"
                    theorem = "MathFleet.W406.Certified." + name
                    if row["exit"] != 0 or row["theorem"] != theorem:
                        raise ValueError("Missing successful reflected theorem")
                    reports[row["root"]] = audit_axioms(archive.read("logs/" + name + ".stdout").decode(), theorem)
                    if reports[row["root"]] != sorted(row["axioms"]):
                        raise ValueError("Actual and recorded axiom audits differ")
            record.update(roots=sorted(ids), axiom_reports=reports, trees=trees)
        elif not is_reflected:
            inventory = json.loads(archive.read("complete-inventory.json"))
            label, theorem = (("SmallFrontier", "supplySmallCuts") if kind == "small"
                              else ("AdaptiveFrontier", "provedAdaptiveCuts"))
            report = json.loads(archive.read(label + ".json"))
            if report["exit"] or report["stderr"]:
                raise ValueError("Missing successful native zero-frontier check")
            record["axioms"] = audit_axioms(report["stdout"], "MathFleet.W406.Forest47." + theorem)
            if kind == "small":
                if (inventory["discharged"], inventory["remaining"], inventory["proved_rows"]) != (4642, 316, 15462):
                    raise ValueError("Wrong original 32-node frontier")
            elif len(inventory) != 203 or sum(r["checked_states"] for r in inventory) != 13890:
                raise ValueError("Wrong adaptive original frontier")
            record["inventory"] = inventory

        def selected(relative):
            if is_reflected:
                match = ROOT_NAME.fullmatch(relative)
                return bool(match and int(match[1]) in ids)
            prefix = "MathFleet/W406/Forest47/" + ("Small" if kind == "small" else "Adaptive")
            return relative.startswith(prefix) and relative.endswith(".lean")

        core = "MathFleet/W114/ZeroThree.lean"
        cuts = "MathFleet/W406/Forest47/Cuts.lean"
        if hashes.get(core) != (CORE_SHA256 if is_reflected else OLD_CORE):
            raise ValueError("Different archived arithmetic core")
        if not is_reflected and hashes.get(cuts) != CUTS:
            raise ValueError("Different CutProofs interface")
        expected_files = {p for p in hashes if selected(p)}
        if not expected_files:
            raise ValueError("Native archive omitted its proof sources")
        seen = set()
        with archive.open("verified-modules.tar.gz") as inner, tarfile.open(fileobj=inner, mode="r|gz") as members:
            for entry in members:
                if not entry.isfile():
                    continue
                name = entry.name
                if name.endswith(".olean") and cached:
                    corresponding = name[:-6] + ".lean"
                    if corresponding not in expected_files and corresponding != core:
                        continue
                    if name in record["cached_oleans"]:
                        raise ValueError("Duplicate archived checked module " + name)
                    destination = cached / name
                    destination.parent.mkdir(exist_ok=True, parents=True)
                    with destination.open("wb") as writer:
                        shutil.copyfileobj(members.extractfile(entry), writer)
                    record["cached_oleans"][name] = file_digest(destination)
                    continue
                if name not in expected_files and name not in {core, cuts}:
                    continue
                if name in seen:
                    raise ValueError("Duplicate archived source " + name)
                seen.add(name)
                raw = members.extractfile(entry).read()
                if hashlib.sha256(raw).hexdigest() != hashes[name]:
                    raise ValueError("Archived source disagrees with its original checksum: " + name)
                if name in expected_files:
                    if kind == "reflection":
                        label = Path(name).stem
                        if archive.read("logs/" + label + ".exit").strip() != b"0":
                            raise ValueError("No zero exit for " + label)
                    if kind in {"small", "adaptive"}:
                        check = json.loads(archive.read(Path(name).stem + ".json"))
                        if check["exit"] != 0 or check["stderr"]:
                            raise ValueError("A component source was not checked in this archived run")
                    put(root, name, raw.decode())
                    record["sources"][name] = hashes[name]
        if not expected_files | {core} <= seen:
            raise ValueError("Some checked Lean sources are missing from the archive")
        if cached:
            required = {Path(path).with_suffix(".olean").as_posix() for path in expected_files | {core}}
            if required != record["cached_oleans"].keys():
                raise ValueError("The reflected architecture cache is incomplete")
    return record


def assemble(root, manifest, cache_root):
    source_manifest = root / "registered-forest-source-manifest.json"
    if not source_manifest.is_file():
        raise ValueError("First stage the registered positive forest")
    profile = json.loads((FRONTIER / "reflection/remaining-profile.json").read_text())
    profile = {r["index"]: r for r in profile["roots"]}
    records = []
    by_root = {}
    small = adaptive = False
    for spec in manifest:
        record = inspect_archive(root, spec, cache_root, profile)
        if (record["kind"] == "small" and small) or (record["kind"] == "adaptive" and adaptive):
            raise ValueError("Duplicate old frontier archive")
        small |= record["kind"] == "small"
        adaptive |= record["kind"] == "adaptive"
        for index in record.get("roots", []):
            if index in by_root:
                raise ValueError("Two source archives claim reflection root " + str(index))
            by_root[index] = record["artifact_id"]
        records.append(record)
    complete = small and adaptive and set(by_root) == set(profile)
    if complete:
        assembly = (FRONTIER / "reflection/AllBoundaryCuts.lean").read_bytes()
        if git_blob(assembly) != "5fc3970650087fdc48d1bdb73544b808db1c2154":
            raise ValueError("The 4958-boundary assembly source does not match")
        put(root, "MathFleet/W406/Forest47/AllBoundaryCuts.lean", assembly.decode())
        put(root, "MathFleet/W406/AllBoundarySolution.lean", (HERE / "AllBoundarySolution.lean").read_text())
    sources, order = graph(root)
    result = {"status": "SOURCE_PREPARED_NATIVE_CHECK_PENDING", "source_complete": complete,
              "small_roots_from_source": 4642 if small else 0,
              "adaptive_roots_from_source": 203 if adaptive else 0,
              "reflected_roots_from_source": sorted(by_root),
              "missing_reflected_roots": sorted(set(profile) - set(by_root)),
              "sources": sources, "compile_order": order, "artifacts": records,
              "registered_forest_source_manifest_sha256": file_digest(source_manifest),
              "requested_final_theorem": "OMA.solution" if complete else None}
    (root / "boundary-source-manifest.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module_root", type=Path)
    parser.add_argument("artifacts", type=Path, help="JSON rows with kind,artifact_id,sha256,source_commit,zip")
    parser.add_argument("--reflection-cache", type=Path, help="Keep immutable reflection oleans outside the module path")
    args = parser.parse_args()
    result = assemble(args.module_root, json.loads(args.artifacts.read_text()), args.reflection_cache)
    print(json.dumps({key: result[key] for key in
                      ("status", "source_complete", "small_roots_from_source", "adaptive_roots_from_source",
                       "reflected_roots_from_source", "missing_reflected_roots")}, indent=2))
