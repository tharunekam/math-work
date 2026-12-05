"""Check earlier Green17 arithmetic chunks in the original Lean kernel."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from datetime import datetime, timezone

BASE = Path("research/math-fleet/workers/w02/runs/20261203T2245Z-green17-h4")
SOURCE = BASE / "progress-2354/hitting-formal/ChunkedEightAudit.lean"
CORE = BASE / "progress-0030/hitting-formal/modular/checked-through-005/PureCut.lean"
STAND_SHA = "e6e7b74fb6ed720a8ceba5b0e8fe2860eb4241524c6e9f44f97c79d9ecbb4474"
SOURCE_HEAD = "45189b33ef86e3cff307f2d750d328e6d536655b"
TOOLCHAIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
DEFINITION = re.compile(r"(?m)^def s(\d+) : State := [^\n]*\n")

def sha(content):
    return hashlib.sha256(content).hexdigest()

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")

def utc():
    return datetime.now(timezone.utc).isoformat()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--inputs", type=Path, help="Local directory containing both original Lean inputs")
    parser.add_argument("--chunks", type=int, nargs="+", required=True)
    parser.add_argument("--timeout", type=int, default=660)
    parser.add_argument("--reuse-core", action="store_true")
    args = parser.parse_args()
    if len(args.chunks) != len(set(args.chunks)) or not all(6 <= n < 221 for n in args.chunks):
        parser.error("Use distinct original chunk IDs from 6 through 220.")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    lean = str(Path(os.environ["LEAN_EXE"]).resolve())
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.33.1," not in version or TOOLCHAIN not in version:
        raise ValueError(version)
    original = ((args.inputs / SOURCE.name) if args.inputs else SOURCE).read_bytes()
    core = ((args.inputs / CORE.name) if args.inputs else CORE).read_bytes()
    if sha(original) != STAND_SHA or hashlib.sha1(b"blob " + str(len(core)).encode() + b"\0" + core).hexdigest() != "441bc7af1df5c347f9732414665f8cc17c46011e":
        raise ValueError("Source pin mismatch")
    stand = original.decode()
    defs = list(DEFINITION.finditer(stand))
    if [int(x[1]) for x in defs] != list(range(221)):
        raise ValueError("Expected 221 consecutive original states")
    cut_end = stand.index("\ndef eightSeeds :", defs[-1].end())
    texts = {i: stand[d.start():(defs[i+1].start() if i+1 < len(defs) else cut_end)] for i,d in enumerate(defs)}
    edges = {i: list(map(int, re.findall(r"s(\d+)", re.search(r"refuteChunk s\d+ \[([^]]*)\]", block)[1]))) for i,block in texts.items()}
    if any(j >= i for i, deps in edges.items() for j in deps):
        raise ValueError("Original certificate dependency order changed")
    def check(name, source, declarations=()):
        path = out / (name + ".lean")
        path.write_text(source)
        command = [lean, "-Dexponentiation.threshold=1024", "-j", "1", "-M", "4200", "-s", "32768", "-o", name + ".olean", path.name]
        rec = {"module": name, "lean_version": version, "source_sha256": sha(path.read_bytes()), "command": command, "cwd": str(out), "LEAN_PATH": str(out), "started_utc": utc()}
        write_json(out / (name + ".running.json"), rec)
        t = time.monotonic()
        log = out / (name + ".log")
        with log.open("wb") as fp:
            try:
                rc = subprocess.run(command, cwd=out, env={**os.environ, "LEAN_PATH": str(out)}, stdout=fp, stderr=subprocess.STDOUT, timeout=args.timeout).returncode
            except subprocess.TimeoutExpired:
                rc = 124
        stdout = log.read_text(errors="replace")
        opname = out / (name + ".olean")
        checked = rc == 0 and opname.is_file()
        for decl in declarations:
            if not re.search(r"'"+ re.escape(decl) + r"' (?:does not depend on any axioms|depends on axioms:)", stdout):
                checked = False
        for axiom_list in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", stdout):
            axioms = {x.strip() for x in axiom_list.split(",") if x.strip()}
            if axioms - {"propext", "Classical.choice", "Quot.sound"}:
                checked = False
        if re.search(r"\bwarning:|\berror:|sorryAx|Lean\.ofReduceBool",stdout):
            checked = False
        rec.update(exit=rc, elapsed_seconds=round(time.monotonic()-t,3), finished_utc=utc(), stdout_sha256=sha(log.read_bytes()), stdout=stdout, object_sha256=sha(opname.read_bytes()) if checked else None, named_theorems=list(declarations), verified=checked)
        write_json(out / (name + ".receipt.json"),rec)
        (out / (name + ".running.json")).unlink()
        print(name, rc, rec["elapsed_seconds"], checked, flush=True)
        if stdout:
            print(stdout.rstrip(),flush=True)
        if not checked:
            raise RuntimeError(f"{name}: {stdout[-1500:]}")
    core_text = core.decode()
    if not args.reuse_core:
        check("PureCut",core_text)
    elif not (out/"PureCut.olean").is_file() or (out/"PureCut.lean").read_bytes() != core:
        raise ValueError("Missing byte-identical original compiled PureCut")
    # Keep all state definitions text-identical to the archived candidate; numeric proofs are independent.
    state_source = "import PureCut\nnamespace GreenHitting\n" + "".join(x[0] for x in defs) + "end GreenHitting\n"
    check("GreenStates",state_source)
    results=[]
    for i in args.chunks:
        block = texts[i]
        deptext = re.search(r"refuteChunk s\d+ (\[[^]]*\]) (\[[^]]*\]) \(by decide \+kernel\)",block)
        if deptext is None:
            raise ValueError(f"Could not isolate unaltered predicate for chunk {i}")
        cuts, data = deptext.groups()
        exact_numeric = f"cutVisit {cuts} 20 s{i} {data} = some []"
        numeric = f"chunkCheck{i}"
        body = f"import GreenStates\nnamespace GreenHitting\nset_option maxHeartbeats 100000000 in\nset_option maxRecDepth 200000 in\ntheorem {numeric} : {exact_numeric} := by decide +kernel\n"
        names=["GreenHitting."+numeric]
        preserved=not edges[i]
        if preserved:
            proof_start=block.index("set_option maxHeartbeats")
            proof=block[proof_start:].replace("(by decide +kernel)",numeric)
            body+=proof.strip()+"\n"
            names.append(f"GreenHitting.p{i}")
        body += "end GreenHitting\n" + "".join("#print axioms "+name+"\n" for name in names)
        name=f"GreenChunk{i:03d}"
        check(name,body,names)
        results.append({"id":i,"original_block_sha256":sha(block.encode()),"original_predecessors":edges[i],"numeric_theorem":names[0],"original_unconditional_cut_theorem_proved":preserved,"original_structural_statement":f"GreenHitting.p{i}" if preserved else None})
        write_json(out/"checked.json",{"scope":"Finite subtrees of the archived eight-seed obstruction. No full H4 result.","original_head":SOURCE_HEAD,"canonical_candidate_sha256":STAND_SHA,"lean_version":version,"completed_chunks":results})

if __name__ == "__main__":
    main()
