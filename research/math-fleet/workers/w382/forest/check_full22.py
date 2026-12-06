"""Check and assemble every compressed population22 case in the ordinary Lean kernel."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import struct
import subprocess
import sys
import tarfile
import time
import zipfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "halves"))
sys.path.insert(0, str(HERE.parent / "unit"))
from assemble import render as assemble
from packed import atoms
from render import geometry
from check_domains import load_original, render_group
from compress_catalogue import MANIFEST, build_range
from publication import publish_verified
from replay_duals import verify

COMPRESSION_RUN = 47589847639
COMPRESSION_SOURCE = "9ca7accfb39067f5a16fbaa75ae9066caadf955d"
NAMESPACE = "Erdos142Interval90.AdjacentHalves."
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def artifact(run, name, source, *, wait=True):
    repository = os.environ["GITHUB_REPOSITORY"]
    deadline = time.monotonic() + 6 * 60 * 60
    while time.monotonic() < deadline:
        run_info = json.loads(subprocess.check_output([
            "gh", "api", f"repos/{repository}/actions/runs/{run}",
        ]))
        assert run_info["head_sha"] == source
        assert run_info["head_branch"] == "research/math-fleet/w382"
        listing = json.loads(subprocess.check_output([
            "gh", "api", f"repos/{repository}/actions/runs/{run}/artifacts?name={name}&per_page=100",
        ]))
        matches = [row for row in listing["artifacts"] if row["name"] == name and not row["expired"]]
        if matches:
            assert len(matches) == 1
            selected = matches[0]
            raw = subprocess.check_output([
                "gh", "api", f"repos/{repository}/actions/artifacts/{selected['id']}/zip",
            ])
            assert len(raw) == selected["size_in_bytes"]
            assert selected["digest"] == "sha256:" + hashlib.sha256(raw).hexdigest()
            return raw, selected
        if not wait:
            return None
        if run_info["status"] == "completed":
            raise RuntimeError(f"Run {run} finished without the required artifact {name}")
        print(json.dumps({"waiting_for": name, "run": run}), flush=True)
        time.sleep(60)
    raise TimeoutError(f"Artifact {name} did not become available")


def zip_entry(raw, name):
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        matches = [entry for entry in archive.namelist() if PurePosixPath(entry).name == name]
        assert len(matches) == 1
        return archive.read(matches[0])


def validate_range(index, receipt, compressed, worker, run):
    subdivisions = MANIFEST["parts_per_archive"]
    lane, slot = divmod(index, subdivisions)
    original = MANIFEST["records"][lane]
    size = original["stop"] - original["first"]
    assert receipt["worker"] == worker and receipt["run"] == str(run)
    assert receipt["population"] == 22 and receipt["index"] == index
    assert receipt["parts"] == len(MANIFEST["records"]) * subdivisions
    assert receipt["first"] == original["first"] + size * slot // subdivisions
    assert receipt["stop"] == original["first"] + size * (slot + 1) // subdivisions
    assert receipt["original_source"] == MANIFEST["source"]
    assert receipt["original_artifact"] == original["artifact"]
    assert receipt["original_archive_sha256"] == original["archive_sha256"]
    assert receipt["original_trace_sha256"] == original["proof_sha256"]
    assert len(compressed) == receipt["compressed_archive_bytes"]
    assert hashlib.sha256(compressed).hexdigest() == receipt["compressed_archive_sha256"]
    proof = gzip.decompress(compressed)
    assert hashlib.sha256(proof).hexdigest() == receipt["compressed_sha256"]
    return proof


def range_input(output, index):
    old = artifact(COMPRESSION_RUN, f"compressed22-part-{index}", COMPRESSION_SOURCE, wait=False)
    if old is not None:
        raw, metadata = old
        receipt = json.loads(zip_entry(raw, f"receipt-{index:02}.json"))
        compressed = zip_entry(raw, f"certificate-{index:02}.jsonl.gz")
        proof = validate_range(index, receipt, compressed, COMPRESSION_SOURCE, COMPRESSION_RUN)
        return receipt, proof, metadata["id"]
    archive_path, receipt_path = build_range(output / "compression", index)
    receipt = read_json(receipt_path)
    proof = validate_range(index, receipt, archive_path.read_bytes(),
                           os.environ["GITHUB_SHA"], os.environ["GITHUB_RUN_ID"])
    return receipt, proof, None


def unpack(data, output):
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        assert all(member.isfile() and PurePosixPath(member.name).name == member.name
                   for member in archive.getmembers())
        archive.extractall(output, filter="data")


def package(output, name, files):
    destination = output / name
    with destination.open("wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0, compresslevel=3) as zipped:
            with tarfile.open(fileobj=zipped, mode="w") as archive:
                for path in sorted(files):
                    assert path.is_file()
                    entry = archive.gettarinfo(path, arcname=path.name)
                    entry.mtime = 0
                    entry.uid = entry.gid = 0
                    entry.uname = entry.gname = ""
                    entry.mode = 0o644
                    entry.pax_headers = {}
                    with path.open("rb") as stream:
                        archive.addfile(entry, stream)
    return destination


def configure(executable):
    spec = importlib.util.spec_from_file_location("stock_full22_checker", HERE.parent / "extrema/check.py")
    checker = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(checker)
    version = subprocess.check_output([str(executable), "--version"], text=True).strip()
    assert "4.33.1" in version and COMPILER in version

    def checked_process(working, log, *arguments):
        command = [str(executable), *arguments]
        log.with_suffix(".command").write_text(json.dumps(command) + "\n")
        with log.open("w", encoding="utf-8", newline="\n") as stream:
            result = subprocess.run(
                command, cwd=working, env=os.environ | {"LEAN_PATH": str(working)},
                stdout=stream, stderr=subprocess.STDOUT, timeout=7200,
            )
        output = log.read_text(encoding="utf-8")
        if result.returncode or re.search(r"(?m)\b(?:warning|error):", output):
            raise RuntimeError(f"{log.stem}: exit {result.returncode}\n{output[-8000:]}")

    checker.checked_process = checked_process
    return checker, version


def fingerprints(build):
    return {
        path.name: digest(path) for path in sorted(build.iterdir())
        if path.is_file() and path.suffix in (".lean", ".olean")
    }


def prepare(output, checker, version):
    original = output / "original"
    build = output / "base"
    original.mkdir()
    build.mkdir()
    original_receipt = load_original(original)
    written = set()

    def restore(module):
        if module == "Std" or module in written:
            return
        source = HERE / "PackedForest.lean" if module == "PackedForest" else original / (module + ".lean")
        shutil.copyfile(source, build / (module + ".lean"))
        for dependency in checker.imports(build / (module + ".lean")):
            restore(dependency)
        checker.kernel(build, module)
        written.add(module)

    restore("PackedForest")
    restore("AdjacentBank")
    rows = geometry()
    identifiers, pages = atoms({tuple(row[:4]) for row in rows}, build, "Full22")

    def compile_module(module):
        checker.kernel(build, module)
        print(json.dumps({"checked": module, "exit_status": 0}), flush=True)

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_module, pages))
    exports = checker.audit(build, "AuditFull22Core", [
        ("PackedForest", NAMESPACE + "PackedForest." + name)
        for name in ("Dual.sound", "sound", "family")
    ] + [("AdjacentBank", NAMESPACE + "bounds_sound")])
    receipt = {
        "worker": os.environ["GITHUB_SHA"], "compiler": version,
        "original_geometric_source": original_receipt["worker"],
        "pages": pages, "identifiers": [[list(row), name] for row, name in identifiers.items()],
        "geometry_rows": len(rows), "axioms": exports, "exit_status": 0,
        "files": fingerprints(build),
    }
    path = build / "kernel22-base.json"
    path.write_text(json.dumps(receipt, indent=2) + "\n")
    archive = package(output, "kernel22-base.tar.gz", list(build.iterdir()))
    commit = publish_verified([archive, path, original / "original-compressed21.zip"],
                     "W382: verify complete22 geometric kernel constructors and all rows; 0 sorry", output)
    print(json.dumps({key: value for key, value in receipt.items()
                      if key not in ("files", "identifiers")} | {"durable_commit": commit}, indent=2), flush=True)


BASE_RUN = 47617173263
BASE_SOURCE = "3e6c2c3558391900b98757383ae32ce579e67bbd"
BASE_ID = 15981873252
BASE_DIGEST = "sha256:0d07fce21b9fcb6039c8f606d9f403599d00001577ae76b5ade7f91f4ae957cb"


def original_base():
    raw, metadata = artifact(BASE_RUN, "full22-kernel-base", BASE_SOURCE)
    assert metadata["id"] == BASE_ID and metadata["digest"] == BASE_DIGEST
    assert len(raw) == 5337307
    return raw, metadata


def verify_base(build, version=None):
    receipt = read_json(build / "kernel22-base.json")
    assert receipt["worker"] == BASE_SOURCE and receipt["exit_status"] == 0
    assert "4.33.1" in receipt["compiler"] and COMPILER in receipt["compiler"]
    if version is not None:
        assert receipt["compiler"] == version
    assert receipt["original_geometric_source"] == "40368458a6a96300334d935f056e3008616655f3"
    assert (build / "PackedForest.lean").read_bytes() == (HERE / "PackedForest.lean").read_bytes()
    assert receipt["files"] == fingerprints(build)
    rows = geometry()
    assert receipt["geometry_rows"] == len(rows)
    assert {tuple(row) for row, _ in receipt["identifiers"]} == {tuple(row[:4]) for row in rows}
    for name in receipt["pages"]:
        assert (build / (name + ".olean")).is_file()
    return receipt


def load_base(output, version):
    raw, metadata = original_base()
    build = output / "build"
    build.mkdir()
    unpack(zip_entry(raw, "kernel22-base.tar.gz"), build)
    return build, verify_base(build, version), metadata

def part(output, index, checker, version):
    assert 0 <= index < 24
    build, base, base_artifact = load_base(output, version)
    prior_names = {path.name for path in build.iterdir()}
    receipt, proof, compression_artifact = range_input(output, index)
    records = [json.loads(line) for line in proof.splitlines()]
    masks = [mask for mask, _ in records]
    assert len(set(masks)) == len(masks) == receipt["stop"] - receipt["first"]
    assert masks == sorted(masks)
    numeric = verify(records, population=22)
    expected = receipt["independent_integer_replay"]
    assert all(numeric[key] == expected[key] for key in ("profiles", "nodes", "leaves", "weighted_rows"))
    assert numeric["denominators"] == {int(key): value for key, value in expected["denominators"].items()}

    identifiers = {tuple(row): label for row, label in base["identifiers"]}
    rows = geometry()
    memberships = [[mask] for mask in masks]
    groups = []
    for first in range(0, len(records), 16):
        name = f"Full22Part{index:02}Group{first//16:04}"
        render_group(range(first, min(first+16, len(records))), records, memberships,
                     rows, identifiers, base["pages"], build, name)
        groups.append(name)

    def compile_module(module):
        checker.kernel(build, module)
        print(json.dumps({"checked": module, "exit_status": 0}), flush=True)

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_module, groups))
    root = f"Full22Part{index:02}Catalogue"
    assemble(groups, build, root, masks)
    compile_module(root)
    exports = checker.audit(build, f"AuditFull22Part{index:02}", [
        (root, NAMESPACE + root + "." + name) for name in ("aligned", "family", "upper")
    ])
    words = build / f"kernel22-words-{index:02}.bin"
    words.write_bytes(b"".join(struct.pack("<Q", mask) for mask in masks))
    result = {
        "worker": os.environ["GITHUB_SHA"], "compiler": version,
        "index": index, "parts": 24, "first": receipt["first"], "stop": receipt["stop"],
        "compression_run": receipt["run"], "compression_source": receipt["worker"],
        "original_artifact": receipt["original_artifact"],
        "original_trace_sha256": receipt["original_trace_sha256"],
        "compression_artifact": compression_artifact, "base_artifact": base_artifact["id"],
        "compressed_sha256": receipt["compressed_sha256"],
        "words_sha256": digest(words), "root": root, "groups": groups,
        "numeric": numeric, "axioms": exports, "exit_status": 0,
        "catalogue_completeness_kernel_verified": False,
        "files": {name: value for name, value in fingerprints(build).items() if name not in prior_names},
    }
    path = build / f"kernel22-part-{index:02}.json"
    path.write_text(json.dumps(result, indent=2) + "\n")
    created = [item for item in build.iterdir() if item.name not in prior_names]
    archive = package(output, f"kernel22-part-{index:02}.tar.gz", created)
    commit = publish_verified([archive, path],
                     f"W382: ordinary-kernel population22 cases {receipt['first']}..{receipt['stop']}; 0 sorry", output)
    print(json.dumps({key: value for key, value in result.items() if key not in ("files", "groups")}
                     | {"durable_commit": commit}, indent=2), flush=True)


def join(output, checker, version):
    build, base, base_artifact = load_base(output, version)
    roots = []
    manifests = []
    catalogue = hashlib.sha256()
    previous = 0
    previous_mask = -1
    for index in range(24):
        raw, source = artifact(os.environ["GITHUB_RUN_ID"], f"full22-kernel-part-{index}",
                               os.environ["GITHUB_SHA"])
        unpack(zip_entry(raw, f"kernel22-part-{index:02}.tar.gz"), build)
        receipt = read_json(build / f"kernel22-part-{index:02}.json")
        assert receipt["worker"] == os.environ["GITHUB_SHA"] and receipt["compiler"] == version
        assert receipt["exit_status"] == 0 and receipt["index"] == index and receipt["parts"] == 24
        assert receipt["first"] == previous < receipt["stop"]
        assert receipt["numeric"]["profiles"] == receipt["stop"] - previous
        previous = receipt["stop"]
        for name, expected in receipt["files"].items():
            assert digest(build / name) == expected, name
        words = build / f"kernel22-words-{index:02}.bin"
        assert digest(words) == receipt["words_sha256"]
        data = words.read_bytes()
        assert len(data) == 8 * receipt["numeric"]["profiles"]
        for (mask,) in struct.iter_unpack("<Q", data):
            assert previous_mask < mask
            previous_mask = mask
        catalogue.update(data)
        roots.append(receipt["root"])
        manifests.append({"index": index, "artifact": source["id"], "receipt": digest(build / f"kernel22-part-{index:02}.json")})
    assert previous == 265779 and catalogue.hexdigest() == MANIFEST["catalogue_sha256"]
    root = "Full22Catalogue"
    assemble(roots, build, root)
    target = build / (root + ".lean")
    source = target.read_text()
    source = "import AdjacentBank\n" + source
    source = source.replace(
        "end " + NAMESPACE + root,
        "theorem upper {selection : Nat → Bool} (free : Free selection 90)\n"
        "    (member : mask selection 0 45 ∈ words) : count selection 0 90 ≤ 40 :=\n"
        "  family bounds_sound free member\n\nend " + NAMESPACE + root,
    )
    target.write_text(source)
    checker.kernel(build, root)
    exports = checker.audit(build, "AuditFull22Catalogue", [
        (root, NAMESPACE + root + "." + name) for name in ("family", "upper")
    ])
    result = {
        "worker": os.environ["GITHUB_SHA"], "compiler": version,
        "profiles": previous, "catalogue_sha256": catalogue.hexdigest(),
        "parts": manifests, "base_artifact": base_artifact["id"],
        "axioms": exports, "exit_status": 0,
        "complete_catalogue_case_bounds_kernel_verified": True,
        "catalogue_completeness_kernel_verified": False,
        "full_upper40_kernel_verified": False,
        "scope": "Every prefix in the exact 265779-member population22 list implies total count at most40.",
        "sources": fingerprints(build),
    }
    path = build / "kernel22-complete.json"
    path.write_text(json.dumps(result, indent=2) + "\n")
    files = [path] + [item for item in build.iterdir()
                     if item.stem in (root, "AuditFull22Catalogue")]
    archive = package(output, "kernel22-join.tar.gz", files)
    commit = publish_verified([archive, path], "W382: join all265779 ordinary-kernel population22 case bounds; 0 sorry", output)
    print(json.dumps({key: value for key, value in result.items() if key != "sources"}
                     | {"durable_commit": commit}, indent=2), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("prepare", "part", "join"))
    parser.add_argument("output", type=Path)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--index", type=int)
    arguments = parser.parse_args()
    directory = arguments.output.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    stock, compiler_version = configure(arguments.executable.resolve())
    if arguments.mode == "prepare":
        prepare(directory, stock, compiler_version)
    elif arguments.mode == "part":
        part(directory, arguments.index, stock, compiler_version)
    else:
        join(directory, stock, compiler_version)
