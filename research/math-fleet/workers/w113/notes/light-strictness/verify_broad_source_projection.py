"""Authenticate, stream and project original C00/C04/C08 sources; optionally check all 19 support cores."""
import argparse
import hashlib
import importlib.util
import json
import lzma
import shutil
import sqlite3
import subprocess
import sys
import tarfile
import tempfile
from contextlib import closing
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORKER = HERE.parents[1]
SOURCES = {0: "e5cd30cbe11f21d576a0ebf41bf4ed7047aeb3fafa85028e0418bae7a064c1bb",
           4: "c8e5a15dfb0eed1201c5ef22070abdcd8b99ceaf686c1eaac9efa9d1bdf1ccfe",
           8: "05fb0499419e1976c48ffc0ecd0df00edb67c04fd67a21a64559047b1358032d"}
ARCHIVE = "6d3ad8b9628951a53b00999cd7714c4299ee3cd04bcba820a48c0607be7b8036"
BASE_OID = "2662b6085689e8da82be13a57125259176af5751"
REGISTRY = "05bd98fb1aea37d8b88a1d98b19e7c7428d79f2c"
SEARCH = "research/math-fleet/workers/w113/search/"
LEAF_DIR = WORKER / "notes/vega-uniform/cycle-envelope/five-cycle-homomorphisms"

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def encoded(obj, sort=False):
    return json.dumps(obj, separators=(",", ":"), sort_keys=sort).encode("ascii")

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def digest_file(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()

def import_bound(path, expected):
    require(digest_file(path) == expected, "unbound verifier " + path.name)
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

def get_blob(repo, oid):
    raw = git(repo, "cat-file", "blob", oid)
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    require(blob == oid, "wrong Git blob " + oid)
    return raw

def reconstruct(repo, cell, dest, scratch, compiler):
    if cell == 0:
        manifest = json.loads(get_blob(repo, "60a3dbd1cdee6534f4319b7204e19adc7ac3ada4"))
        archive = scratch / "original.xz"
        with archive.open("wb") as joined:
            for item in manifest["parts"]:
                oid = git(repo, "rev-parse", REGISTRY + ":" + item["path"]).decode().strip()
                raw = get_blob(repo, oid)
                require(len(raw) == item["bytes"] and sha(raw) == item["sha256"], "original part digest")
                joined.write(raw)
        require(archive.stat().st_size == manifest["bytes"] and digest_file(archive) == manifest["sha256"],
                "complete matching normalized archive")
        with lzma.open(archive) as original, dest.open("wb") as out:
            shutil.copyfileobj(original, out, 1 << 20)
        return

    archive = scratch / "frozen.tar.xz"
    archive.write_bytes(get_blob(repo, BASE_OID))
    require(digest_file(archive) == ARCHIVE, "frozen frontier digest")
    original = scratch / "working-source.json"
    name = f"endpoints-cell{cell:02}.json"
    with tarfile.open(archive) as tar, original.open("wb") as out:
        member = next(m for m in tar.getmembers() if m.name.removeprefix("./") == name)
        with tar.extractfile(member) as src:
            shutil.copyfileobj(src, out)
    receipt = json.loads((WORKER / f"checks/C{cell:02}-hosted-lowering.json").read_bytes())["provenance"]
    require(receipt["cell"] == cell and receipt["sha256"] == SOURCES[cell], "wrong shard registry")
    with closing(sqlite3.connect(scratch / "frontiers.sqlite")) as db:
        db.execute("CREATE TABLE nodes (path TEXT PRIMARY KEY, object BLOB NOT NULL) WITHOUT ROWID")
        def ingest():
            with closing(compiler.IndexedNodes(original)) as idx:
                m = {k: v for k, v in idx.metadata.items() if k != "nodes"}
                db.executemany("INSERT INTO nodes VALUES (?,?)", ((path, encoded(idx[path], True)) for path in idx))
                return m
        baseline = ingest()
        require(baseline["cell"] == cell, "wrong baseline cell")
        for shard, oid in enumerate(receipt["input_shard_oids"]):
            require(git(repo, "rev-parse", receipt["branch_head"] + ":" + SEARCH
                        + f"endpoint-results/cell{cell:02}-shard{shard}.json.xz").decode().strip() == oid,
                    "shard path and SHA")
            original.write_bytes(lzma.decompress(get_blob(repo, oid)))
            m = ingest()
            require(m["cell"] == cell and m["shard"] == shard and m["archive"] == ARCHIVE
                    and m["pending"] == [] and m["roots_sha256"] == sha(encoded(baseline["pending"][shard::4], True)),
                    "shard topology")
        with dest.open("wb") as out:
            out.write(b'{"base":' + encoded(baseline["base"]) + b',"cell":' + encoded(cell) + b',"nodes":{')
            for i, (key, value) in enumerate(db.execute("SELECT path, object FROM nodes ORDER BY path")):
                out.write((b"," if i else b"") + encoded(key) + b":" + value)
            out.write(b'},"pending":[]}')

def project(cell, original, compiler, exact, expected, projection_file=None):
    require(digest_file(original) == SOURCES[cell], "full original normalized SHA")
    with closing(compiler.IndexedNodes(original)) as idx:
        base = idx.metadata["base"]
        require(idx.metadata["cell"] == cell and idx.metadata["pending"] == []
                and base == compiler.getbase(cell), "source base or unresolved paths")
        visited = set()
        splits, terminal = [], []
        def walk(path):
            require(path in idx.offsets and path not in visited, "missing or duplicated path")
            visited.add(path)
            if path in idx.splits:
                mask = idx.splits[path]["mask"]
                require(type(mask) is int and 0 < mask < 8191, "nonphysical split")
                splits.append([path, mask])
                walk(path + "0")
                walk(path + "1")
            else:
                terminal.append(path)
        walk("")
        require(visited == set(idx.offsets) and len(terminal) == len(splits) + 1, "incomplete binary partition")
        count = {k: 0 for k in ["policies", "positiveProductTerms", "positiveSquares", "positiveDensityTerms",
                                 "zeroCoefficientTerms", "largestContextIndex"]}
        proof_count = total_core_tests = exact_tests = 0
        unresolved = {}
        exact_candidates = {}
        census = json.loads((LEAF_DIR / "six-positive-templates.json").read_bytes())
        masks = [x["support"] for x in census["maps"]]
        cores = [m for m in masks if m.bit_count() == 9]
        require(len(cores) == 19 and masks == [m for m in range(8192) if any(m & f == f for f in cores)], "support census")
        digest = hashlib.sha256()
        total_bytes = 0
        def emit(b):
            nonlocal total_bytes
            digest.update(b)
            total_bytes += len(b)
            if projection_file:
                projection_file.write(b)
        emit(b'{"base":' + encoded(base) + b',"splits":' + encoded(splits) + b',"leaves":[')
        for number, path in enumerate(terminal):
            node = idx[path]
            require(node["kind"] == "endpoint_mixture" and node["policies"], "invalid terminal")
            require(all(len(p) == 5 and Fraction(p[2]) > 0 for p in node["policies"]), "invalid endpoint weight")
            policies = len(node["policies"])
            count["policies"] += policies
            pairs, squares, density = [], [], False
            for term in node["terms"]:
                coefficient = Fraction(term[-1])
                require(coefficient >= 0, "negative generator")
                if not coefficient:
                    count["zeroCoefficientTerms"] += 1
                    continue
                if term[0] == "density":
                    density = True
                    count["positiveDensityTerms"] += 1
                elif term[0] == "square":
                    require(len(term[1]) == 13 and all(type(x) is int for x in term[1]), "original integer square")
                    squares.append(term[1]); count["positiveSquares"] += 1
                else:
                    i, j, _ = term
                    require(type(i) is int and type(j) is int and 0 <= i <= j < len(base) + len(path)
                            and j < 256, "invalid original product indices")
                    pairs.append((i << 8) | j); count["positiveProductTerms"] += 1
                    count["largestContextIndex"] = max(j, count["largestContextIndex"])
            entry = [path, dict(pairs=pairs, squares=squares, density=density, policies=policies)]
            emit((b"," if number else b"") + encoded(entry))
            if exact:
                rows = list(base)
                for depth, bit in enumerate(path):
                    mask = idx.splits[path[:depth]]["mask"]
                    direction = 1 if bit == "1" else -1
                    rows.append([direction * (2 * ((mask >> i) & 1) - 1) for i in range(13)])
                # The equality search only needs the sign of each generator's multiplier.
                terms = [(i >> 8, i & 255, 1) for i in pairs] + [("square", sq, 1) for sq in squares]
                survivors = []
                for core in cores:
                    total_core_tests += 1
                    if exact.exclude_equality(rows, terms, 8191, core):
                        proof_count += 1
                    else:
                        unresolved.setdefault(path, []).append(core)
                        survivors.append(core)
                for mask in masks:
                    if not any(mask & core == core for core in survivors):
                        continue
                    exact_tests += 1
                    if not exact.exclude_equality(rows, terms, mask, mask):
                        exact_candidates.setdefault(path, []).append(mask)
        emit(b"]}")
        result = dict(cell=cell, normalizedSourceSHA256=SOURCES[cell], normalizedBytes=original.stat().st_size,
                      projectionSHA256=digest.hexdigest(), projectionBytes=total_bytes,
                      splits=len(splits), leaves=len(terminal), **count)
        require(all(expected[k] == v for k,v in result.items()), "independent source projection mismatch")
        if exact:
            request_path = HERE / "remaining-endpoint-branches.json"
            require(hashlib.sha1(b"blob " + str(request_path.stat().st_size).encode()
                                 + b"\0" + request_path.read_bytes()).hexdigest()
                    == "b6390b0101f84487d3c8d34b57115b1eb3c8af86", "incorrect pinned independent target list")
            claimed = json.loads(request_path.read_bytes())[str(cell)]
            expected_exact = {p: sorted(ms) for p, ms in claimed.items()}
            actual_exact = {p: sorted(ms) for p, ms in exact_candidates.items()}
            require(actual_exact == expected_exact, "independent exact path / support set differs from committed list")
            result.update(mandatoryCoreTests=total_core_tests, excluded=proof_count,
                          unresolvedMandatoryCores=unresolved, directExactTests=exact_tests,
                          exactPathSupportCandidates=exact_candidates,
                          exactCandidateCount=sum(map(len, exact_candidates.values())),
                          originalCandidateMapCommit="2ba887e959b9c15cca0b38ef65849fe839db01e4")
        return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cell", type=int, choices=sorted(SOURCES), required=True)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--repo", type=Path, help="math-work Git checkout retaining the pinned blobs")
    inputs.add_argument("--normalized", type=Path, help="direct original compact JSON, raw or XZ-compressed")
    parser.add_argument("--project-to", type=Path, help="optionally retain streamed projection")
    parser.add_argument("--prove-cores", action="store_true", help="also run the exact product/square elimination on all nineteen cores")
    args = parser.parse_args()
    require(not sys.flags.optimize, "enable Python assertions")
    compiler = import_bound(WORKER / "search/compile_hosted_cell.py", "19cf42e42914445303c3009b69e72992d2cc861a9f0e2e3c262f08b1ad82b104")
    exact = import_bound(LEAF_DIR / "verify_strict_regional_products.py", "4adcadda4d9881245553022eccf1ee3adab27deae40505e01463c7b717b04762") if args.prove_cores else None
    expected = json.loads((HERE / "source-projection-receipts.json").read_bytes())[str(args.cell)]
    with tempfile.TemporaryDirectory() as directory:
        temp = Path(directory)
        source = temp / "normalized.json"
        if args.repo:
            reconstruct(args.repo, args.cell, source, temp, compiler)
        elif args.normalized.suffix == ".xz":
            with lzma.open(args.normalized) as stream, source.open("wb") as out:
                shutil.copyfileobj(stream, out, 1 << 20)
        else:
            source = args.normalized
        if args.project_to:
            with args.project_to.open("xb") as sink:
                output = project(args.cell, source, compiler, exact, expected, sink)
        else:
            output = project(args.cell, source, compiler, exact, expected)
        print(json.dumps(output, indent=2))

if __name__ == "__main__":
    main()
