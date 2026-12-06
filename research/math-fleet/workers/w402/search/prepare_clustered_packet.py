"""Rebuild the bounded-size tables, restore the clean seven-file graph submission, and run upstream lint."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_explicit_pages import digest, stage


def lean_body(source):
    return "\n".join(line for line in source.split("\n")
                     if not line.startswith(("import ", "#print axioms "))).strip()


def read_exact(path, checksum):
    raw = path.read_bytes()
    if digest(raw) != checksum:
        raise ValueError("unexpected source digest: " + str(path))
    return raw.decode("utf-8")


def main(worker, canonical, packet):
    reg = json.loads((worker/"checker/clustered-packet.json").read_bytes())
    clustered = json.loads((worker/"checker/clustered-positions.json").read_bytes())
    explicit = json.loads((worker/"checker/explicit-positions.json").read_bytes())
    paired = json.loads((worker/"checker/paired-packet.json").read_bytes())
    if len(reg["files"]) != 7 or len({row["path"] for row in reg["files"]}) != 7:
        raise ValueError("unexpected proof set")
    if subprocess.check_output(["git","rev-parse","HEAD"],cwd=canonical).decode().strip() != reg["canonical"]:
        raise ValueError("wrong canonical base")
    parent = (canonical/reg["parent_path"]).read_bytes()
    if hashlib.sha1(b"blob " + str(len(parent)).encode() + b"\0" + parent).hexdigest() != reg["parent_blob"]:
        raise ValueError("wrong original proposition")
    packet.mkdir(parents=True,exist_ok=True)
    roots = [read_exact(worker/"packet-seven"/row["path"], row["sha256"]) for row in paired["files"][:2]]
    dependencies = [read_exact(worker/row["source"], row["sha256"]) for row in reg["support"]]
    imports = sorted({line for text in [roots[0], *dependencies] for line in text.splitlines()
                      if line.startswith("import Mathlib.")})
    header = roots[0].splitlines()[0] + "\n" + "\n".join(imports)
    proof = (header + "\n\n/-! The bounded graph step reduces to four short-distance hypotheses. "
             "The shared finite-graph lemmas verify the certificates used by its descendants. -/\n\n")
    output = [proof + "\n\n".join(lean_body(t) for t in [roots[0], *dependencies]) + "\n",roots[1]]
    full = {}
    with TemporaryDirectory() as directory:
        temp = Path(directory)
        for distance in range(2,10):
            name = "ExplicitDistance" + str(distance) + ".lean"
            folder = temp / str(distance)
            folder.mkdir()
            if distance <= 6:
                stage(worker,folder,distance,explicit)
                original = folder/name
            else:
                original = worker/"explicit"/name
            row = next(r for r in clustered["targets"] if r["distance"] == distance)
            read_exact(original,row["original_sha256"])
            target = folder/"clustered.lean"
            cmd = ["node",worker/"search/clustered_tables.mjs",original,target,
                   worker/"checker/clustered-positions.json",str(distance)]
            result = subprocess.run(cmd,capture_output=True,timeout=300,check=True)
            report = packet/"finite"/name.replace(".lean",".json")
            report.parent.mkdir(exist_ok=True)
            report.write_bytes(result.stdout)
            full[distance] = lean_body(read_exact(target,row["sha256"]))
    for distance in range(2,7):
        entry = paired["files"][distance]
        text = (worker/"subset-packet"/entry["path"]).read_text(encoding="utf-8")
        declaration = "theorem OMA.solution"
        if text.count(declaration) != 1:
            raise ValueError("expected the original registered proof wrapper")
        wrapper = declaration + text.split(declaration)[1]
        wrapper = wrapper.replace("Erdos64BoundedCycles.long_mark_distance","W402.long_mark_distance")
        parts = [full[distance]] if distance < 6 else [full[x] for x in range(6,10)]
        output.append(text.splitlines()[0]+"\n\n"+"\n\n".join(parts)+"\n\n"+wrapper)
    for entry, staged in zip(reg["files"],output,strict=True):
        raw = staged.encode("utf-8")
        if len(raw) != entry["bytes"] or len(raw) > 512*1024 or digest(raw) != entry["sha256"] or raw != (worker/entry["source"]).read_bytes():
            raise ValueError("registered proof reconstruction differs: " + entry["path"])
        for root in [canonical,packet/"files"]:
            target = root/entry["path"]
            if target.exists():
                raise ValueError("target already exists: " + str(target))
            target.parent.mkdir(exist_ok=True,parents=True)
            target.write_bytes(raw)
    for entry in reg["files"]:
        command = [sys.executable,"-I","-X","utf8","tools/lint.py",entry["path"],"data/catalog.json"]
        checked = subprocess.run(command,cwd=canonical,capture_output=True)
        output = packet/"lint"/(Path(entry["path"]).name+".json")
        output.parent.mkdir(exist_ok=True)
        output.write_bytes(checked.stdout)
        output.with_suffix(".stderr.log").write_bytes(checked.stderr)
        if checked.returncode or not json.loads(checked.stdout)["ok"]:
            raise ValueError("canonical lint failed: " + entry["path"])
    group_ids = {"pilot":[0,1,6],**{f"group{k}":[k+2] for k in range(4)}}
    for name,ids in group_ids.items():
        (packet/(name+".txt")).write_bytes(("\n".join(reg["files"][i]["path"] for i in ids)+"\n").encode())
    (packet/"sha256.txt").write_bytes("".join(r["sha256"]+"  "+r["path"]+"\n" for r in reg["files"]).encode())
    (packet/"manifest.json").write_bytes((json.dumps(reg,indent=2)+"\n").encode())
    print("W402_CLUSTERED_PACKET",json.dumps(clustered["coverage"],sort_keys=True),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["worker","canonical","packet"]:
        parser.add_argument(name,type=lambda value: Path(value).resolve())
    raise SystemExit(main(**vars(parser.parse_args())))
