"""Audit all native W406 positive-row certificate receipts against W114's immutable inputs.

Pass the directory of checked kernel tarballs and a math-work checkout containing the
two pinned W114 evidence files. Extracting the archives onto disk is unnecessary.
"""
import argparse
import gzip
import hashlib
import json
import tarfile
from pathlib import Path
from catalogue import CATALOGUE, GZIP_BLOB, ROOT, ROOT_BLOB, W114, checked_bytes, proposition
from kernel_inventory import COMPILER, COMPACT_PROOF_SORT, MINIMAL_MODULES, MODULES, checked_names, source_for

def sha(blob):
    return hashlib.sha256(blob).hexdigest()

def inspect(path, records):
    groups = []
    with tarfile.open(path, "r:gz") as archive:
        def data(name):
            stream = archive.extractfile(name)
            if stream is None:
                raise ValueError(f"{path}: unreadable file {name}")
            return stream.read()
        receipt = json.loads(data("receipt.json"))
        for name, digest in receipt["sha256"].items():
            if sha(data(name)) != digest:
                raise ValueError(f"{path}: wrong bytes in {name}")
        inputs = json.loads(data("results/inputs.json"))
        compact = {**MODULES, "ProofSort": COMPACT_PROOF_SORT}
        minimal = inputs["module_sha256"] == MINIMAL_MODULES
        if (inputs["w114_commit"] != W114 or inputs["catalogue_blob"] != GZIP_BLOB or
                inputs["root_blob"] != ROOT_BLOB or inputs["module_sha256"] not in (compact, MINIMAL_MODULES) or
                COMPILER not in inputs["compiler"] or "version 4.33.1," not in inputs["compiler"]):
            raise ValueError(f"{path}: unrecognized compiler or immutable inputs")
        for name in sorted(archive.getnames()):
            if not (name.startswith("results/rows_") and name.endswith(".json")):
                continue
            info = json.loads(data(name))
            a,b = info["first_row"], info["last_row"]
            if not 0 <= a <= b < len(records) or info["rows"] != b-a+1:
                raise ValueError(f"{path}: invalid indices for {name}")
            selected = [(i,proposition(records[i])) for i in range(a,b+1)]
            source = data(name[:-5]+".lean")
            stdout = data(name[:-5]+".log")
            expected_cmd = ["lean","-j1","-M"]
            if (info["exit_status"] != 0 or info["command"][:3] != expected_cmd or
                    info["command"][4] != "-DwarningAsError=true" or
                    Path(info["command"][-1]).name != Path(name[:-5]+".lean").name or
                    source != source_for(selected, minimal) or sha(source) != info["source_sha256"] or
                    sha(stdout) != info["stdout_sha256"] or not checked_names(selected,stdout.decode())):
                raise ValueError(f"{path}: wrong Lean proposition, command or axiom report in {name}")
            groups.append((a,b,info["elapsed_seconds"]))
    groups.sort()
    if not groups or sum(b-a+1 for a,b,_ in groups) != receipt["accepted_contiguous"]:
        raise ValueError(f"{path}: receipt count does not match independent commands")
    if receipt["first"] != groups[0][0] or receipt["last"] != groups[-1][1]:
        raise ValueError(f"{path}: archive range differs from its proof sources")
    return groups

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("evidence",type=Path)
    parser.add_argument("--through",type=int,default=3972,help="inclusive end for an interim audit")
    args = parser.parse_args()
    if not 0 <= args.through <= 3972:
        parser.error("the inclusive end must be in the W114 inventory")
    blobs = checked_bytes(args.evidence/CATALOGUE,GZIP_BLOB)
    records = [json.loads(checked_bytes(args.evidence/ROOT,ROOT_BLOB))["root"],
               *(json.loads(line) for line in gzip.decompress(blobs).splitlines())]
    if len(records)!=3973:
        raise ValueError("unexpected number of W114 rows")
    next_index = 0
    runtime = 0.
    commands = 0
    files = []
    paths = list(args.directory.glob("combined-kernel-*.tar.gz"))
    for path,groups in sorted(((p,inspect(p,records)) for p in paths), key=lambda v:v[1][0][0]):
        for a,b,elapsed in groups:
            if a != next_index:
                raise ValueError(f"{path}: expected row {next_index}, found group {a}..{b}")
            next_index = b+1
            runtime += elapsed
            commands += 1
        files.append({"archive":path.name,"sha256":sha(path.read_bytes()),"first":groups[0][0],
                      "last":groups[-1][1],"commands":len(groups)})
    if next_index != args.through+1:
        raise ValueError(f"certified rows end at {next_index-1}, expected {args.through}")
    rows = records[:next_index]
    terminal = sum(bool(r["witness"].get("terminal")) for r in rows)
    print(json.dumps({"w114_commit":W114,"source_root_git_blob":ROOT_BLOB,"source_catalogue_git_blob":GZIP_BLOB,
                      "compiler_commit":COMPILER,"covered_rows":len(rows),"independent_lean_commands":commands,
                      "priced_rows":len(rows)-terminal,"terminal_rows":terminal,
                      "ordered_successors":sum(len(r["witness"]["children"]) for r in rows),
                      "empty_axiom_reports":len(rows),"sum_process_wall_seconds":round(runtime,3),
                      "first":0,"last":args.through,"archives":files},indent=2))
if __name__ == "__main__":
    main()
