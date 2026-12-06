"""Compose complete left-prefix classifications with original checked geometric suffix proofs."""
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import zipfile

from native_project import configure

HERE = Path(__file__).resolve().parent
SAMPLE_SOURCE = "89a17814955b57268977687e77ff0cbe13167890"
ORIGINAL_NAMESPACE = "Erdos142Interval90.AdjacentHalves"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fetch_artifact(number, expected):
    data = subprocess.check_output(["gh", "api",
        f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{number}/zip"])
    assert digest(data) == expected, number
    return zipfile.ZipFile(io.BytesIO(data))


def text_bytes(data):
    return data.replace(b"\r\n", b"\n")


def install(build, prior, stock):
    archived = {}
    def register(name, data):
        if re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.(?:lean|olean)", name):
            if name in archived and archived[name] != data:
                raise ValueError("colliding original module " + name)
            archived[name] = data

    with fetch_artifact(15941156610, "69db3fed8ea0362b8fe5e4054cf40d311cc7ab042160b778a8786be904db6ba5") as base:
        matching = [p for p in base.namelist() if PurePosixPath(p).name == "adjacent-base.tar.gz"]
        assert len(matching) == 1
        compressed = base.read(matching[0])
        assert digest(compressed) == "b528043a918fabe178ecba93f395b82407e0d922fc5eeaf8587e8dd6f7f2b1a5"
    with tarfile.open(fileobj=io.BytesIO(compressed), mode="r:gz") as archive:
        for item in archive:
            if item.isfile():
                name = PurePosixPath(item.name).name
                if name.endswith((".lean", ".olean")):
                    register(name, archive.extractfile(item).read())

    with fetch_artifact(15948341705, "2852434f532ffae95f5cdfa0e20ef160bda32efc2561bd92cee844fe9a940bfc") as archive:
        entries = {PurePosixPath(p).name: p for p in archive.namelist() if not p.endswith("/")}
        receipt = json.loads(archive.read(entries["suffix-receipt.json"]))
        assert receipt["worker"] == SAMPLE_SOURCE and receipt["exit_status"] == 0
        assert all(set(values) <= stock.ALLOWED for values in receipt["axioms"].values())
        for name, path in entries.items():
            if name.endswith((".lean", ".olean")):
                data = archive.read(path)
                if name.endswith(".lean") and name[:-5] in receipt["generated_sha256"]:
                    assert digest(data) == receipt["generated_sha256"][name[:-5]]
                register(name, data)

    # Preserve the modules the local classifier just compiled. Every overlapping
    # source must agree after normalizing the platform newline convention.
    for name, data in sorted(archived.items()):
        if not name.endswith(".lean"):
            continue
        dst = build / name
        if dst.exists():
            assert text_bytes(dst.read_bytes()) == text_bytes(data), name
        else:
            dst.write_bytes(data)
        obj = dst.with_suffix(".olean")
        if not obj.exists() and obj.name in archived:
            obj.write_bytes(archived[obj.name])
    for name, expected in (("EndpointReduction", "8b4a9f53d32faa50ff881fcb58d35bc3b971a08d"),
                           ("IntervalMonotone", "0b9c300690d11d293cd8675eb836c66df7515be0")):
        raw = (prior / (name + ".lean")).read_bytes()
        ident = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        assert ident == expected
        (build / (name + ".lean")).write_bytes(raw)
        stock.kernel(build, name)
    cnf = (HERE.parent / "lean/CatalogueCNF.lean").read_bytes()
    assert digest(cnf) == "23a506954c661c88438101817c29f8fef78bad99ae33413e1f53affc8862d950"
    (build / "CatalogueCNF.lean").write_bytes(cnf)
    stock.kernel(build, "CatalogueCNF")
    stock.kernel(build, "SparseSuffix")
    return receipt


def main(build, prior, executable):
    stock, version, _ = configure(build, prior, executable)
    completed = json.loads((build / "prefix22-complete.json").read_bytes())
    assert completed["worker"] == os.environ["GITHUB_SHA"] and completed["exit_status"] == 0
    plan = json.loads((HERE / "anchored-prefix22.json").read_bytes())
    rows = {part["prefix"]: part for part in plan["parts"]}
    assert completed["catalogue_sha256"] == plan["ordered_catalogue_sha256"]
    selected = []
    for part in completed["parts"]:
        row = rows[part["prefix"]]
        assert part["ordered_sha256"] == row["ordered_sha256"] and part["exit_status"] == 0
        assert row["profiles"] == len(row["assignments"]) == part["profiles"]
        selected.append(row)
    sample = (HERE.parent / "affine/sparse22-sample.jsonl.gz").read_bytes()
    assert digest(sample) == "171cdbb69c738b485cc44f884fbf7ccbdad345c30fad2c5955f1b4fdb5e15242"
    anchors = [json.loads(line)["anchor"] for line in gzip.decompress(sample).splitlines()]
    assert len(anchors) == 33
    original = install(build, prior, stock)
    ids = sorted({index for row in selected for _, index in row["assignments"]})
    for index in ids:
        name = f"SuffixAnchor{index:02}"
        assert ORIGINAL_NAMESPACE + "." + name + ".suffix" in original["axioms"]
        stock.kernel(build, name)
    shutil.copyfile(HERE / "AnchoredSuffixBridge.lean", build / "AnchoredSuffixBridge.lean")
    stock.kernel(build, "AnchoredSuffixBridge")
    namespace = "Erdos142Interval90.AnchoredPrefix"
    exports = [("AnchoredSuffixBridge", namespace + "." + name)
               for name in ("frontFree", "contains_of_mask", "total_of_suffix")]
    def save(name, lines):
        (build / (name + ".lean")).write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
        stock.kernel(build, name)
    options = ["open FourTermInterval FourTermInterval.Extrema",
               "set_option maxRecDepth 65536", "set_option maxHeartbeats 0"]
    groups = []
    for first in range(0, len(selected), 16):
        batch = selected[first:first+16]
        name = f"AnchoredClassSet{first//16:02}"
        groups.append(name)
        local_ids = sorted({i for row in batch for _, i in row["assignments"]})
        lines = ["import AnchoredSuffixBridge"] + [
            f'import Prefix22Case{row["prefix"]:07}' for row in batch
        ] + [f"import SuffixAnchor{i:02}" for i in local_ids]
        lines += ["", f"namespace {namespace}.{name}", *options, ""]
        for row in batch:
            key = row["prefix"]
            source = f"FourTermInterval.Capped.Prefix22Case{key:07}"
            lines += [f"theorem class{key} {{s : Nat → Bool}} (free : Free s 90)",
                      f"    (initial : mask s 0 21 = {key}) (size : count s 0 45 = 22) :",
                      "    count s 0 90 ≤ 40 := by",
                      f"  have member := {source}.complete s (frontFree free) initial size",
                      f"  simp only [{source}.words, List.mem_cons, List.not_mem_nil, or_false] at member"]
            assignments = row["assignments"]
            if len(assignments) > 1:
                lines += ["  rcases member with " + " | ".join(f"word{i}" for i in range(len(assignments)))]
            for i, (word, index) in enumerate(assignments):
                assert word & anchors[index] == anchors[index]
                hyp = "member" if len(assignments) == 1 else f"word{i}"
                mark = "  " if len(assignments) == 1 else "  · "
                proof = f"{ORIGINAL_NAMESPACE}.SuffixAnchor{index:02}.suffix free"
                lines += [f"{mark}exact total_of_suffix size ({proof} (contains_of_mask {hyp} (by decide +kernel)))"]
            lines.append("")
        keys = [row["prefix"] for row in batch]
        lines += [f"def classes : List Nat := {keys}",
                  "theorem upper {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 22)",
                  "    (member : mask s 0 21 ∈ classes) : count s 0 90 ≤ 40 := by",
                  "  simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at member"]
        if len(keys) == 1:
            lines += [f"  exact class{keys[0]} free member size"]
        else:
            lines += ["  rcases member with " + " | ".join(f"q{i}" for i in range(len(keys)))]
            lines += [f"  · exact class{key} free q{i} size" for i, key in enumerate(keys)]
        lines += [f"end {namespace}.{name}"]
        save(name, lines)
        exports.append((name, namespace + "." + name + ".upper"))
    top = "AnchoredClassCatalogue"
    lines = ["import " + group for group in groups] + ["", f"namespace {namespace}.{top}", *options]
    lines += ["def classes : List Nat := " + " ++ ".join(f"{g}.classes" for g in groups),
              "theorem upper {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 22)",
              "    (member : mask s 0 21 ∈ classes) : count s 0 90 ≤ 40 := by"]
    if len(groups) == 1:
        lines += [f"  exact {groups[0]}.upper free size member"]
    else:
        lines += ["  simp only [classes, List.mem_append] at member",
                  "  rcases member with " + " | ".join(f"q{i}" for i in range(len(groups)))]
        lines += [f"  · exact {group}.upper free size q{i}" for i, group in enumerate(groups)]
    lines += [f"end {namespace}.{top}"]
    save(top, lines)
    exports.append((top, namespace + "." + top + ".upper"))
    report = {
        "source": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
        "compiler": version, "classes": len(selected), "profiles": completed["profiles"],
        "original_suffix_run": 47551705752, "original_suffix_modules": ids,
        "scope": "Every free 90-site selection with 22 sites in its first half and an indicated 21-site initial mask has size at most 40.",
        "covers_all_population22": False, "exit_status": 0,
        "axioms": stock.audit(build, "AuditAnchoredClasses", exports),
        "sources": {p.name: digest(p.read_bytes()) for p in sorted(build.glob("Anchored*.lean"))},
    }
    (build / "anchored-class-receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report), flush=True)

if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
