"""Prepare verified Linux FC dependencies and the targets to rebuild for the pinned 1052 checker.

Usage: python3 -I portable-fc-cache.py FORMAL_CHECKOUT OUTPUT_DIRECTORY
The first run needs Git, HTTPS and libzstd. The supplied checkout is read-only.
"""
import argparse
import ctypes
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile
import urllib.request

if not __debug__:
    raise RuntimeError("This verifier requires Python with assertions enabled")


PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PREVIOUS = "a425ca3eb797fe927cb88c950565fdcbbbbada70"
DATASET = "62c9a0c924c219baf1fc9310ae5399e5f338c01a"
CHECKSUM_FILE = "225a13757b0ad1d7937c3743adcb708f1d32052e969e5237f9672712469ec491"
SOURCE_MANIFEST = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
UNIT = "FormalConjectures.ErdosProblems.1052"
ROOT_OLEAN = "260e47e0d099d07fc3b11be02829604c6701c4d0e1d78d1737531ce66f35db64"
URL = (
    "https://huggingface.co/datasets/MoteMath/lean-builds-google-deepmind-formal-conjectures/"
    f"resolve/{DATASET}/builds/v4.33.1/x86_64-unknown-linux-gnu/a425ca3eb797-f9a6bcdff7a272a5/"
)
IMPORT = re.compile(r"^(?:(?:public|private|meta|all)\s+)*import\s+(?:(?:meta|all)\s+)*([^\s]+)$")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def git_tree(repo, revision):
    result = {}
    for line in git(repo, "ls-tree", "-r", revision).decode().splitlines():
        metadata, filename = line.split("\t", 1)
        result[filename] = metadata.split()[2]
    return result


def imports(source):
    depth = 0
    for raw in source.splitlines():
        clean = []
        i = 0
        while i < len(raw):
            if raw.startswith("/-", i):
                depth += 1
                i += 2
            elif depth and raw.startswith("-/", i):
                depth -= 1
                i += 2
            elif depth:
                i += 1
            elif raw.startswith("--", i):
                break
            else:
                clean.append(raw[i])
                i += 1
        line = "".join(clean).strip()
        if not line or line in ("module", "prelude"):
            continue
        match = IMPORT.fullmatch(line)
        if not match:
            if re.match(r"^(?:(?:public|meta|private)\s+)*import\b", line):
                raise ValueError(f"Unsupported header: {line}")
            break
        module = match[1].replace("«", "").replace("»", "")
        if module.startswith("FormalConjectures"):
            yield module


def plan(formal, comparison):
    assert git(formal, "rev-parse", "HEAD").decode().strip() == PIN
    assert digest((formal / "lake-manifest.json").read_bytes()) == SOURCE_MANIFEST
    current = git_tree(formal, PIN)
    old = git_tree(comparison, PREVIOUS)
    for file in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        assert current[file] == old[file], file
    identical = {}
    entries = []
    def visit(module):
        if module in identical:
            return identical[module]
        file = module.replace(".", "/") + ".lean"
        payload = (formal / file).read_bytes()
        gitblob = hashlib.sha1(b"blob " + str(len(payload)).encode() + b"\0" + payload).hexdigest()
        assert gitblob == current[file], file
        direct = list(imports(payload.decode()))
        children = [visit(name) for name in direct]
        identical[module] = (old.get(file) == gitblob) and all(children)
        entries.append({"module": module, "source_blob": gitblob, "earlier_source_blob": old.get(file),
                        "direct_fc_imports": direct, "identical": identical[module]})
        return identical[module]
    visit(UNIT)
    assert len(identical) == 282 and sum(identical.values()) == 266
    return entries


def fetch(name, span=None):
    headers = {"User-Agent": "pinned-fc-cache-replay", "Accept-Encoding": "identity"}
    url = URL + name
    if span is not None:
        start, stop, total = span
        headers["Range"] = f"bytes={start}-{stop-1}"
        url += f"?download=true&verified_range={start}-{stop-1}"
    with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=90) as stream:
        if span is not None:
            assert stream.status == 206, "The server must honor the byte range"
            assert stream.headers["Content-Range"] == f"bytes {start}-{stop-1}/{total}"
            result = stream.read(stop - start + 1)
            assert len(result) == stop - start
            return result
        return stream.read()


def records(data):
    return [json.loads(line) for line in data.splitlines()]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("formal", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("--comparison", type=Path, help="Git repository already holding the earlier source tree")
    args = ap.parse_args()
    formal = args.formal.resolve()
    output = args.output.resolve()
    output.mkdir(exist_ok=True, parents=True)
    if any(output.iterdir()):
        raise ValueError("Use an empty output directory")
    comparison = args.comparison
    if comparison is None:
        comparison = output / "earlier-source.git"
        subprocess.run(["git", "init", "--quiet", "--bare", str(comparison)], check=True)
        git(comparison, "fetch", "--quiet", "--depth=1", "--filter=blob:none",
            "https://github.com/google-deepmind/formal-conjectures.git", PREVIOUS)
    entries = plan(formal, comparison)
    selected = {x["module"] for x in entries if x["identical"]}
    (output / "source-plan.json").write_text(json.dumps(entries, indent=2) + "\n")
    rebuild = [x["module"].replace(".1052", ".«1052»") for x in entries if not x["identical"]]
    (output / "pinned-lake-targets.txt").write_text("".join("+" + name + ":olean\n" for name in rebuild))
    checksum_data = fetch("SHA256SUMS.txt")
    assert digest(checksum_data) == CHECKSUM_FILE
    sums = {name: checksum for checksum, name in (line.split(maxsplit=1) for line in checksum_data.decode().splitlines())}
    def verified(name):
        payload = fetch(name)
        assert digest(payload) == sums[name], name
        return payload
    assert digest(verified("lake-manifest.json")) == SOURCE_MANIFEST
    manifest = json.loads(verified("manifest.json"))
    assert manifest["commit"] == PREVIOUS
    shard, = manifest["shards"]
    frames = {x["module"]: x for x in records(verified("shards/frames.jsonl"))}
    by_path = {x["path"]: x for x in records(verified("shards/index.jsonl")) if x["module"] in selected | {UNIT}}
    zstd = ctypes.CDLL("libzstd.so.1")
    zstd.ZSTD_decompress.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_char_p, ctypes.c_size_t]
    zstd.ZSTD_decompress.restype = ctypes.c_size_t
    stats = {}
    for label, group in (("matching", selected), ("root-sample", {UNIT})):
        group_frames = [frames[m] for m in sorted(group)]
        start = min(x["offset"] for x in group_frames)
        stop = max(x["offset"] + x["length"] for x in group_frames)
        block = fetch(shard["name"], (start, stop, shard["bytes"]))
        expected = {p: x for p, x in by_path.items() if x["module"] in group}
        written = set()
        for f in group_frames:
            offset = f["offset"] - start
            frame = block[offset:offset + f["length"]]
            assert f["shard"] == shard["name"] and digest(frame) == f["sha256"]
            buf = ctypes.create_string_buffer(f["raw_length"])
            assert zstd.ZSTD_decompress(buf, len(buf), frame, len(frame)) == len(buf)
            with tarfile.open(fileobj=io.BytesIO(buf.raw)) as archive:
                for member in archive:
                    if member.isdir():
                        continue
                    path = Path(member.name)
                    name = str(path)
                    assert member.isfile() and not path.is_absolute() and ".." not in path.parts
                    assert path.parts[:3] in ((".lake", "build", "ir"), (".lake", "build", "lib"))
                    assert name in expected and expected[name]["module"] == f["module"] and name not in written
                    content = archive.extractfile(member).read()
                    assert len(content) == expected[name]["bytes"] and digest(content) == expected[name]["sha256"]
                    dest = output / label / path
                    dest.parent.mkdir(exist_ok=True, parents=True)
                    dest.write_bytes(content)
                    written.add(name)
        assert written == set(expected)
        stats[label] = {"modules": len(group), "files": len(written), "range_bytes": stop - start}
    root = output / "root-sample/.lake/build/lib/lean/FormalConjectures/ErdosProblems/1052.olean"
    assert digest(root.read_bytes()) == ROOT_OLEAN
    # Reference hashes come from genuine independent compilations at PIN.
    # Three modules also have ordinary, non-synthetic Lake traces at PIN.
    samples = {
        "Algebra/GradedMonoid": ("01582c30e8d01c71d1216fd98a25bc9540253dbdc7eadbfa72e7295becbc887a", "a89399d6dd15f312"),
        "Algebra/GCDMonoid/Finset": ("a071f4fa357411c79cadff47ef51e4c1d1ba34398b6c96fb430945effed18e7e", "663f6e92879cff3f"),
        "Algebra/Group/Action/Pointwise/Set/Basic": ("79373085ff61f83d9acdfd9fe869e452fa9e10660bb07ad21c26ab9e35ba0aca", "a70b95d43fdaab79"),
        "Lean/Elab/InfoTree/Util": ("2c5bcdab8d52cffd1c722145058a8175110c6b8fb9fa431bb660095c4b9df837", None),
    }
    sample_tree = output / "matching/.lake/build/lib/lean/FormalConjecturesForMathlib"
    for module, (object_hash, dependency_hash) in samples.items():
        part = sample_tree / module
        assert digest(part.with_suffix(".olean").read_bytes()) == object_hash
        if dependency_hash:
            trace = json.loads(part.with_suffix(".trace").read_text())
            assert trace["synthetic"] is False and trace["depHash"] == dependency_hash
    receipt = {"dataset": DATASET, "build_source": PREVIOUS, "pinned_source": PIN, "root_olean": ROOT_OLEAN,
               "rebuild_count": len(rebuild), "matched_reference_oleans": 4,
               "matched_reference_lean_dependency_hashes": 3, "products": stats}
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))

if __name__ == "__main__":
    main()
