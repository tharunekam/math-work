"""Prepare the complete growing-graph submission and invoke the canonical linter."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from paired_packet import build as build_paired
from packed_tables import pack_tables


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def section(text, namespace):
    tag = "namespace " + namespace + "\n"
    end = "end " + namespace + "\n"
    first = text.index(tag)
    last = text.index(end, first) + len(end)
    return text[first:last].strip()


def main(worker, canonical, packet, registration):
    packet.mkdir(parents=True, exist_ok=True)
    numerical = json.loads((worker/"checker/physical-growth-cases.json").read_bytes())
    registered = json.loads((worker / registration).read_bytes())
    if subprocess.check_output(["git","rev-parse","HEAD"],cwd=canonical).decode().strip() != registered["canonical"]:
        raise ValueError("canonical base changed")
    parent_object = subprocess.check_output(
        ["git", "rev-parse", "HEAD:" + registered["parent_path"]], cwd=canonical
    ).decode().strip()
    if parent_object != registered["parent_blob"]:
        raise ValueError("registered theorem prerequisite changed")
    files = registered["files"]
    if len(files) != 7 or len({f["path"] for f in files}) != 7:
        raise ValueError("invalid submission set")
    for f in files:
        source = (worker/f["source"]).read_bytes()
        if digest(source) != f["sha256"] or len(source) != f["bytes"] or len(source) > 512*1024:
            raise ValueError("clean proof file differs: " + f["path"])
        for root in (packet/"files", canonical):
            target = root/f["path"]
            target.parent.mkdir(parents=True,exist_ok=True)
            if target.exists():
                raise ValueError("target is already present: " + str(target))
            target.write_bytes(source)
    structural = (worker / "edge-minimal/EdgeMinimal.lean").read_bytes()
    if digest(structural) != registered["structural_repair"]["source"]:
        raise ValueError("structural reduction source differs from the repaired kernel input")
    embedded = structural.decode("utf-8").split("namespace W402.EdgeMinimal", 1)[1].split("#print axioms", 1)[0].strip()
    root_source = (packet / "files" / files[0]["path"]).read_text(encoding="utf-8")
    if root_source.count(embedded) != 1:
        raise ValueError("registered parent must contain the exact repaired edge-minimal reduction")
    bad=[]
    for f in files:
        command=[sys.executable,"-I","-X","utf8","tools/lint.py",f["path"],"data/catalog.json"]
        proc=subprocess.run(command,cwd=canonical,capture_output=True)
        report=packet/"lint"/(Path(f["path"]).name+".json")
        report.parent.mkdir(exist_ok=True)
        report.write_bytes(proc.stdout)
        report.with_suffix(".stderr.log").write_bytes(proc.stderr)
        if proc.returncode or not json.loads(proc.stdout)["ok"]:
            print(proc.stdout.decode(errors="replace"),flush=True)
            bad.append(f["path"])
    if bad:
        raise ValueError("canonical linter rejected "+", ".join(bad))
    if "reconstruction" in registered:
        with TemporaryDirectory() as reconstruction:
            result = subprocess.run(
                ["node", worker / registered["reconstruction"], worker, reconstruction],
                check=True, capture_output=True, timeout=180,
            )
            (packet / "reconstruction.json").write_bytes(result.stdout)
            for f in files:
                new = (Path(reconstruction) / f["path"]).read_bytes()
                if new != (worker / f["source"]).read_bytes():
                    raise ValueError("self-contained declaration reconstruction differs: " + f["path"])
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        build_paired(worker, scratch)
        paired = json.loads((worker/"checker/paired-packet.json").read_bytes())["files"]
        roles = {f["role"]:f["path"] for f in paired}
        explicit = json.loads((worker/"checker/explicit-positions.json").read_bytes())
        for c in numerical["cases"]:
            d = c["distance"]
            role = f"distance {d}" if d <= 5 else "distance six or greater"
            base = (scratch/roles[role]).read_text(encoding="utf-8")
            ns = "Erdos64BoundedCycles.LocalDistance"+str(d)
            head = "PairedCore4" if d == 4 else "PairedCore"
            old = scratch/f"Original{d}.lean"
            old.write_bytes(("import "+head+"\n\n"+section(base,ns)+"\n\n#print axioms "+ns+".complete\n").encode())
            pins = next(r for r in explicit["numerical_sources"] if r["distance"] == d)
            if digest(old.read_bytes()) != pins["original_sha256"]:
                raise ValueError("original finite input changed")
            direct = scratch/f"Direct{d}.lean"
            subprocess.run(["node",worker/"search/direct_positions.mjs",old,
                worker/f"search/certificates/near-distance{d}.json.gz",direct,
                worker/"checker/explicit-positions.json",str(d)], check=True, timeout=600)
            recoded, _ = pack_tables(direct.read_text(encoding="utf-8"))
            if digest(recoded.encode()) != pins["direct_packed_sha256"]:
                raise ValueError("position table packing differs")
            recoded = recoded.replace("import "+head+"\n","import ExplicitGraphCore\n",1)
            recoded = recoded.replace("r.pivot r.neighborhoods r.seen","r.pivot r.neighborhoods r.matrix r.seen",1)
            ready = scratch/f"Explicit{d}.lean"
            ready.write_bytes(recoded.encode())
            generated = scratch/f"Growth{d}.lean"
            command = ["node",worker/"search/physical_growth_case.mjs",old,ready,
                       worker/"checker/explicit-positions.json",str(d),generated]
            proc = subprocess.run(command, capture_output=True, timeout=1800, check=True)
            actual = json.loads(proc.stdout)
            report = packet/"finite"/f"distance{d}.json"
            report.parent.mkdir(exist_ok=True)
            report.write_bytes(proc.stdout)
            for key in ("distance","rows","extensions","fuel","database_rows","program_roots","checked_nodes","witnesses"):
                if actual[key] != c[key]:
                    raise ValueError(f"distance {d} changed in {key}")
            raw=generated.read_bytes()
            if digest(raw) != c["sha256"] or raw != (worker/c["path"]).read_bytes():
                raise ValueError("finite source differs from archived candidate")
            child = (packet/"files"/next(f["path"] for f in files if f["role"]==role)).read_text(encoding="utf-8")
            ns = "Erdos64BoundedCycles.GrowthDistance"+str(d)
            if section(raw.decode(),ns) != section(child,ns):
                raise ValueError("published child differs from independently replayed graph")
    groups={"pilot":[files[k]["path"] for k in (0,1,6)]}
    groups.update({f"group{k}":[files[k+2]["path"]] for k in range(4)})
    for lane, paths in groups.items():
        (packet/(lane+".txt")).write_bytes(("\n".join(paths)+"\n").encode())
    (packet/"sha256.txt").write_bytes("".join(f["sha256"]+"  "+f["path"]+"\n" for f in files).encode())
    (packet/"manifest.json").write_bytes(json.dumps(registered,indent=2).encode()+b"\n")
    print("W402_GROWTH_STOCK_INPUT",json.dumps(numerical["totals"],sort_keys=True),flush=True)


if __name__ == "__main__":
    args=argparse.ArgumentParser(description=__doc__)
    for path in ("worker","canonical","packet"):
        args.add_argument(path,type=lambda raw:Path(raw).resolve())
    args.add_argument("--registration", choices=(
        "checker/growth-packet.json", "checker/self-contained-packet.json",
    ), default="checker/growth-packet.json")
    main(**vars(args.parse_args()))
