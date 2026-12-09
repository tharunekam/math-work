"""Authenticate the frozen 12-site palette corpora and check their complete Lean coverage."""
import argparse
import gzip
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
from zipfile import ZipFile

ROOT = Path("research/lefttosolve/Erdos19.erdos_19")
BASE = "c93507485d0b276bdba9605f4094c92578363fc0"
PACKED = "85bd415955218ddb32cb239b6564db29f03a4f6e"
VERSION = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
NAMES = {10: "Ten", 11: "Eleven"}
COUNTS = {10: 593407, 11: 354149}
MODEL_HASHES = {
    10: "fe7589af7ac9cbc66756066e2b641225b927882707140a4233d0b9adbf83d826",
    11: "aa3ca0ae89129e8c7909238c08b4bb2333e0d1c13a549728b41ee44bd5532d71",
}
TAPE_HASHES = {
    10: "9eeaa87c62049796f3fe68b3084bbb02f7a3c20f90a4ba2cb476ba06a07face4",
    11: "4b7d443944f7fe427143f4321358d9af7b2a3d43496ed9593189dd78943ec546",
}
CODE_HASHES = {
    10: "40519919475c9aa9758f1e1d06896cc6b788e9182ee0e786c136436abfdb018d",
    11: "e1d79d76f6883bba826e164a5bd8fcbfb535aee605cce168a50995cd2df14e55",
}
SHARDS = 4
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")

def read_json(path):
    return json.loads(path.read_bytes())

def digest(path):
    with path.open("rb") as stream:
        return sha256(stream.read()).hexdigest()

def compile_module(kernel, stage, dependencies, name):
    source = stage / (name + ".lean")
    reports = re.findall(r"^#print axioms (.+)$", source.read_text(), re.M)
    assert reports, name
    cmd = [str(kernel), "-j1", "-DElab.async=false", "-DwarningAsError=true",
           "--json", "-o", name + ".olean", source.name]
    leanpath = os.pathsep.join([".", str(dependencies.resolve())])
    (stage / (name + ".command")).write_text("LEAN_PATH=" + shlex.quote(leanpath) + " " + shlex.join(cmd) + "\n")
    result = subprocess.run(cmd, cwd=stage, env={**os.environ, "LEAN_PATH": leanpath}, capture_output=True)
    (stage / (name + ".stdout")).write_bytes(result.stdout)
    (stage / (name + ".stderr")).write_bytes(result.stderr)
    (stage / (name + ".exit")).write_text(str(result.returncode) + "\n")
    assert result.returncode == 0 and not result.stderr, (name, result.stdout[-3000:], result.stderr[-1000:])
    messages = [json.loads(line) for line in result.stdout.splitlines()]
    assert len(messages) == len(reports), (name, messages)
    result_audits = []
    for expected, msg in zip(reports, messages):
        assert msg["severity"] == "information", msg
        audit = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", msg["data"])
        no_axioms = msg["data"] == f"'{expected}' does not depend on any axioms"
        assert no_axioms or (audit and audit[1] == expected and set(audit[2].split(", ")) <= ALLOWED), msg
        result_audits.append(msg["data"])
    return {"module": name, "audits": result_audits, "exit": result.returncode,
            "source_sha256": digest(source), "olean_sha256": digest(stage / (name + ".olean"))}

def unpack_stream(folder, manifest, name, out):
    entry = manifest[name]
    parts = []
    for part in entry["parts"]:
        block = (folder / "streams" / part["name"]).read_bytes()
        size = len(block)
        assert size == part.get("size", part.get("bytes"))
        assert sha256(block).hexdigest() == part["sha256"]
        assert sha1(b"blob " + str(size).encode() + b"\0" + block).hexdigest() == part["git"]
        parts.append(block)
    archive = b"".join(parts)
    assert len(archive) == entry.get("size", entry.get("bytes"))
    assert sha256(archive).hexdigest() == entry["sha256"]
    out.write_bytes(gzip.decompress(archive))

def prepare(kernel, stage):
    canonical = Path("packet") / ROOT
    worker = Path("worker/research/math-fleet/workers/w9061618/research")
    assert subprocess.check_output(["git", "-C", "packet", "rev-parse", "HEAD"], text=True).strip() == BASE
    assert subprocess.check_output(["git", "-C", "worker", "rev-parse", "HEAD"], text=True).strip() == PACKED
    deps = stage / "deps"
    deps.mkdir(parents=True)
    source_dir = {"E19Packed": worker, "E19FastPacked": worker, "E19PaletteDecision": canonical / "ten-line-census",
                  "E19PaletteJoin": canonical / "eleven-line-census"}
    reports = []
    for name, folder in source_dir.items():
        shutil.copyfile(folder / (name + ".lean"), deps / (name + ".lean"))
        reports.append(compile_module(kernel, deps, deps, name))
    write_json(deps / "dependencies.json", reports)
    for tool, folder in [("make-palette-pages.py", "ten-line-census"), ("check-palette-pages.py", "ten-line-census"),
                         ("join-palette-pages.py", "eleven-line-census")]:
        shutil.copyfile(canonical / folder / tool, stage / tool)
    for rank, ordinal in NAMES.items():
        tag = ordinal.lower()
        folder = canonical / (tag + "-line-census")
        data = stage / tag
        data.mkdir()
        manifest = read_json(folder / "streams/manifest.json")
        unpack_stream(folder, manifest, "models.ndjson.gz", data / "models.ndjson")
        tape = data / "palette-witnesses.bin"
        if rank == 10:
            tape.write_bytes(gzip.decompress((folder / "rank-10-palette-witnesses.bin.gz").read_bytes()))
        else:
            unpack_stream(folder, manifest, "palette-witnesses.bin.gz", tape)
        assert digest(data / "models.ndjson") == MODEL_HASHES[rank]
        assert sum(1 for _ in (data / "models.ndjson").open("rb")) == COUNTS[rank]
        assert tape.stat().st_size == 5 * COUNTS[rank] and digest(tape) == TAPE_HASHES[rank]
        with ZipFile(canonical / ("support-twelve-kernel-colorings/rank-" + tag) /
                     "sources-and-complete-checker-receipts.zip") as bank:
            for name in ["models.txt", "codes.txt"]:
                (data / name).write_bytes(("\n".join(bank.read(name).decode().splitlines()) + "\n").encode())
        colors = read_json(folder / ("rank-10-colors.json" if rank == 10 else "colors.json"))
        assert digest(data / "models.txt") == colors["bank_sha256"]
        assert digest(data / "codes.txt") == CODE_HASHES[rank]
    write_json(stage / "provenance.json", {"inputs_commit": BASE, "packed_commit": PACKED,
               "checker_commit": os.environ["GITHUB_SHA"], "rank_counts": COUNTS, "model_hashes": MODEL_HASHES,
               "tape_hashes": TAPE_HASHES, "lean_version": subprocess.check_output([str(kernel), "--version"], text=True).strip()})

def chunkname(rank, index):
    return "E19PaletteRank" + NAMES[rank] + "Shard" + str(index)

def partition(rank, index):
    return (COUNTS[rank] * index // SHARDS, COUNTS[rank] * (index + 1) // SHARDS)

def shard(kernel, stage, inputs, rank, index):
    data = inputs / NAMES[rank].lower()
    first, end = partition(rank, index)
    name = chunkname(rank, index)
    subprocess.run([sys.executable, str(inputs / "make-palette-pages.py"), str(data / "models.ndjson"),
                    str(data / "palette-witnesses.bin"), str(data / "models.txt"), str(data / "codes.txt"),
                    str(stage), "--name", "E19PaletteRank" + NAMES[rank] + "Page", "--page-size", "128",
                    "--start", str(first), "--count", str(end-first)], check=True)
    pages = read_json(stage / "palette-pages.json")
    record_expr = re.compile(r"^  \(\[([0-9,]+)\],\.(?:smaller|table [0-9]+|five [0-9]+)\),?$")
    ordinal = first
    with (data / "models.ndjson").open("rb") as rows:
        for _ in range(first):
            next(rows)
        for page in pages:
            assert ordinal == page["first"]
            before = ordinal
            for line in (stage / (page["module"] + ".lean")).read_text().splitlines():
                match = record_expr.fullmatch(line)
                if match:
                    assert list(map(int, match[1].split(","))) == json.loads(next(rows)), (page["module"], ordinal)
                    ordinal += 1
            assert ordinal == before + page["records"]
    assert ordinal == end
    subprocess.run([sys.executable, str(inputs / "check-palette-pages.py"), str(kernel), str(stage),
                    str(inputs / "deps")], check=True)
    subprocess.run([sys.executable, str(inputs / "join-palette-pages.py"), str(kernel), str(stage),
                    str(inputs / "deps"), name], check=True)
    joined = read_json(stage / "palette-join.json")
    assert joined["first"] == first and joined["records"] == end-first and joined["modules"][-1]["module"] == name
    files = {p.name: digest(p) for p in sorted(stage.iterdir()) if p.is_file()}
    write_json(stage / "shard.json", {"rank": rank, "index": index, "first": first, "end": end, "module": name,
               "version": VERSION, "checker_commit": os.environ["GITHUB_SHA"], "files": files})

def join(kernel, stage, inputs, rank):
    deps = inputs / "deps"
    deps_hashes = read_json(deps / "dependencies.json")
    for module in deps_hashes:
        assert digest(deps / (module["module"] + ".olean")) == module["olean_sha256"]
    roots = []
    records = []
    for index in range(SHARDS):
        folder = Path("shards") / str(index)
        manifest = read_json(folder / "shard.json")
        first, end = partition(rank, index)
        name = chunkname(rank, index)
        assert (manifest["rank"], manifest["index"], manifest["first"], manifest["end"]) == (rank, index, first, end)
        assert (manifest["version"], manifest["module"], manifest["checker_commit"]) == (VERSION, name, os.environ["GITHUB_SHA"])
        for file, expected in manifest["files"].items():
            source = folder / file
            assert source.name == file and digest(source) == expected
            if source.suffix == ".olean":
                target = stage / source.name
                assert not target.exists(), target
                os.link(source, target)
        roots.append(name)
        records.append({"first": first, "end": end, "module": name, "manifest_sha256": digest(folder/"shard.json")})
    name = "E19Complete" + NAMES[rank] + "LinePalette"
    a,b,c,d = roots
    text = "\n".join(["import E19PaletteJoin", *["import "+root for root in roots], "",
                      "namespace " + name, "open E19PaletteJoin",
                      f"def models : List (List Nat) := ({a}.models ++ {b}.models) ++ ({c}.models ++ {d}.models)",
                      f"theorem covers : CoveredList models := append (append {a}.covers {b}.covers) (append {c}.covers {d}.covers)",
                      "end " + name, "#print axioms " + name + ".covers", ""])
    (stage / (name + ".lean")).write_text(text)
    receipt = compile_module(kernel, stage, deps, name)
    receipt.update({"rank": rank, "records": COUNTS[rank], "model_sha256": MODEL_HASHES[rank],
                    "shards": records, "provenance": read_json(inputs/"provenance.json")})
    write_json(stage / "complete-receipt.json", receipt)
    print(json.dumps(receipt, indent=2))

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["prepare", "shard", "join"])
    p.add_argument("--kernel", type=Path, required=True)
    p.add_argument("--stage", type=Path, required=True)
    p.add_argument("--inputs", type=Path, default=Path("inputs"))
    p.add_argument("--rank", type=int, choices=NAMES)
    p.add_argument("--index", type=int, choices=range(SHARDS))
    args = p.parse_args()
    assert not sys.flags.optimize
    kernel = args.kernel.resolve()
    assert VERSION in subprocess.check_output([str(kernel), "--version"], text=True)
    args.stage.mkdir(exist_ok=True, parents=True)
    if args.mode == "prepare":
        prepare(kernel, args.stage)
    elif args.mode == "shard":
        shard(kernel, args.stage, args.inputs, args.rank, args.index)
    else:
        join(kernel, args.stage, args.inputs, args.rank)
