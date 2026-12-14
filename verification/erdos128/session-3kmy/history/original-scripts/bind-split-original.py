"""Materialize the actual split Lean sources used by a native W160 checker shard."""
import argparse
import hashlib
import json
import re
from pathlib import Path
from zipfile import ZipFile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def bind(archive_path, artifact, original, destination, root_ids):
    require(sha(archive_path.read_bytes()) == artifact["sha256"], "archive identity")
    result = {}
    with ZipFile(archive_path) as archive:
        named = archive.namelist()
        require(len(named) == len(set(named)), "duplicate ZIP members")
        hashes = {file: h for h, file in (row.split("  ", 1) for row in
                  archive.read("SHA256SUMS").decode().splitlines())}

        def read(name):
            data = archive.read(name)
            require(sha(data) == hashes[name], name)
            return data

        compiler = read("compiler.log").decode()
        require("4.33.1" in compiler and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in compiler,
                "compiler revision")
        verdict = json.loads(read("verdict.json"))
        commands = {row["label"]: row for row in json.loads(read("commands.json"))}
        for root in root_ids:
            name = f"Root{root}"
            target = f"W160Ten{name}.sparse_root"
            record = verdict["roots"][str(root)]
            require(record["ok"] and record["declaration"] == target, name)
            old = (original / f"{name}.lean").read_bytes()
            require(old == read(f"original-{name}.lean"), name + " original source")
            body = read(f"sources/{name}.lean")
            before = re.findall(rb"^theorem sparse_root\s*:\s*Good\s+(\w+)", old, re.M)
            after = re.findall(rb"^theorem sparse_root\s*:\s*Good\s+(\w+)", body, re.M)
            require(len(before) == 1 and before == after, name + " exported cell")
            pattern = rb"^(?:private )?def " + before[0] + r" : Array ℕ := (#\[[^\n]*\])$".encode()
            array = re.findall(pattern, old, re.M)
            require(len(array) == 1 and array == re.findall(pattern, body, re.M), name + " vertex array")
            direct = re.findall(rb"^import ([^\n]+)$", body, re.M)
            children = [name + "Slice" + str(i) for i in range(len(direct))]
            require(children and [s.decode() for s in direct] == children, name + " split imports")
            ten_cover = (original / "TenCover.lean").read_bytes()
            require(ten_cover == read("sources/TenCover.lean"), "shared ten-class definitions")
            objects, sources = {}, {}
            for module in children + [name]:
                source = read(f"sources/{module}.lean")
                if module != name:
                    require(re.findall(rb"^import ([^\n]+)$", source, re.M) == [b"TenCover"],
                            module + " imports")
                module_compile = commands[f"module-{module}"]
                require(module_compile.get("exit", module_compile.get("exit_code")) == 0, module + " compile")
                objects[module] = sha(read(f"objects/{module}.olean"))
                sources[module] = sha(source)
                out = destination / (module + ".lean")
                if out.exists():
                    require(out.read_bytes() == source, str(out))
                else:
                    out.write_bytes(source)
            fresh = read(f"fresh-{name}.log")
            require(sha(fresh) == record["fresh_stdout_sha256"] == commands[f"fresh-{name}"]["stdout_sha256"],
                    name + " fresh log")
            require(commands[f"fresh-{name}"].get("exit", commands[f"fresh-{name}"].get("exit_code")) == 0,
                    name + " fresh import")
            dep = re.search(re.escape("'" + target + "' depends on axioms:") + r"\s*\[([^\]]+)\]", fresh.decode())
            allowed = {"Quot.sound", "Classical.choice", "propext"}
            require(dep and set(dep.group(1).split(", ")) == set(record["axioms"]) <= allowed, name + " axioms")
            result[name] = dict(artifact=artifact["id"], run=artifact["run"], original_sha256=sha(old),
                                source_sha256=sha(body), fresh_sha256=sha(fresh), ordered_slices=children,
                                module_sources=sources, archived_objects=objects)
    return result


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ("archive", "artifacts", "original", "destination", "result"):
        ap.add_argument(key, type=Path)
    ap.add_argument("roots", type=int, nargs="+")
    args = ap.parse_args()
    artifact = next(a for a in json.loads(args.artifacts.read_bytes()) if a["id"] == int(args.archive.stem))
    args.destination.mkdir(parents=True, exist_ok=True)
    rows = bind(args.archive, artifact, args.original, args.destination, args.roots)
    args.result.write_text(json.dumps(rows, sort_keys=True, indent=2) + "\n")
    print(f"Bound {len(rows)} native roots and {sum(len(r['ordered_slices']) for r in rows.values())} slice modules.")
