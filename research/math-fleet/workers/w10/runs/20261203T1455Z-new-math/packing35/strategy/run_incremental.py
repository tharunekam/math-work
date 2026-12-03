"""Bounded, explicitly assigned incremental experiment with exact receipts."""
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

sys.dont_write_bytecode = True
import signed_model as m

ROOT = Path(__file__).resolve().parent
OUTPUT = Path("/tmp/w10-180210011b6a-packing/strategy/incremental")
SOLVER = "/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical"


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def prepare():
    meta = json.loads((ROOT / "incremental-model.json").read_text())
    source = Path(meta["base_cnf"])
    assert digest(source) == meta["base_cnf_sha256"]
    reduced = next(r for r in meta["incremental_inputs"] if r["tag"] == "transpose-representatives")
    flags = reduced["cube_to_flag"]
    assert len(flags) == len(set(flags)) == 331
    clause = (" ".join(map(str, flags)) + " 0\n").encode("ascii")
    target = OUTPUT / "one-small-corner-normalized-331.inccnf"
    ordinary_hash = hashlib.sha256()
    ordinary_hash.update(f"p cnf {meta['variables']} {meta['clauses']+1}\n".encode("ascii"))
    with source.open("rb") as src, target.open("wb") as out:
        assert src.readline().startswith(b"p cnf ")
        out.write(b"p inccnf\n")
        for block in iter(lambda: src.read(1 << 20), b""):
            out.write(block)
            ordinary_hash.update(block)
        out.write(clause)
        ordinary_hash.update(clause)
        for flag in flags:
            out.write(f"a {flag} 0\n".encode("ascii"))
    info = dict(input=str(target), input_sha256=digest(target),
                base_cnf_sha256=meta["base_cnf_sha256"],
                normalized_ordinary_cnf_sha256=ordinary_hash.hexdigest(),
                variables=meta["variables"], ordinary_clauses=meta["clauses"]+1,
                cube_count=331, cube_to_flag=flags,
                cube_to_catalog=reduced["cube_to_catalog"],
                added_representative_or=flags,
                scope="Normalized input: cube OR is explicitly present. Transpose normalization is justified geometrically; no symmetry of the packing is assumed.")
    (ROOT / "incremental-normalized-model.json").write_text(json.dumps(info, indent=2)+"\n")
    return meta, info


def validate_witness(output, meta):
    true = {int(v) for line in output.splitlines() if line.startswith("v ")
            for v in line[2:].split() if int(v) > 0}
    tiles = m.baseline.PYRAMIDS
    chosen = [t for i, t in enumerate(tiles, 1) if i in true]
    used = set()
    for t in chosen:
        cells = m.baseline.cells(t)
        assert len(cells) == 5 and cells <= m.BOARD and used.isdisjoint(cells)
        used |= cells
    holes = m.BOARD-used
    assert len(chosen) >= 242 and len(holes) <= 15
    assert len(holes & m.QUADS[0]) <= 3
    for index, point in enumerate(sorted(m.BOARD), len(tiles)+1):
        assert (index in true) == (point in holes)
    assert m.score(holes) == (1, 1, 1, 1)
    selected = [row for row in meta["mapping"] if row["flag"] in true]
    assert len(selected) == 1
    assert {tuple(p) for p in selected[0]["holes"]} == holes & m.QUADS[0]
    return dict(valid=True, tile_count=len(chosen), tiles=chosen, holes=sorted(holes),
                selected_flag=selected[0]["flag"], catalog_index=selected[0]["catalog_index"],
                checks="Independent geometric nonoverlap, board containment, tile count, exact hole variables, NW catalog, signed balances.")


def main():
    meta, info = prepare()
    log = OUTPUT / "normalized-331-c10000-t300.log"
    command = [SOLVER, "--seed=0", "--stats", "-v", "-c", "10000", "-t", "300", info["input"]]
    started = datetime.now(timezone.utc).isoformat()
    before = time.monotonic()
    print(json.dumps(dict(started_utc=started, command=command, log=str(log))), flush=True)
    timeout = False
    with log.open("w") as f:
        try:
            result = subprocess.run(command, stdout=f, stderr=subprocess.STDOUT, timeout=310)
            returncode = result.returncode
        except subprocess.TimeoutExpired:
            returncode = None
            timeout = True
    elapsed = time.monotonic()-before
    output = log.read_text()
    rows = {}
    rx = re.compile(r"^c (?:CUBE|cube) (\d+) (UNSATISFIABLE|SATISFIABLE|inconclusive) in ([0-9.]+) sec", re.M)
    mapping = {row["flag"]: row for row in meta["mapping"]}
    for match in rx.finditer(output):
        cube = int(match[1])
        assert 1 <= cube <= info["cube_count"] and cube not in rows
        flag = info["cube_to_flag"][cube-1]
        rows[cube] = dict(cube=cube, flag=flag, catalog_index=mapping[flag]["catalog_index"],
                          status={"UNSATISFIABLE":"UNSAT", "SATISFIABLE":"SAT", "inconclusive":"UNKNOWN"}[match[2]],
                          seconds=float(match[3]))
    for cube, flag in enumerate(info["cube_to_flag"], 1):
        if cube not in rows:
            rows[cube] = dict(cube=cube, flag=flag, catalog_index=mapping[flag]["catalog_index"],
                              status="UNREPORTED", seconds=None)
    counts = dict(Counter(row["status"] for row in rows.values()))
    status = {0:"UNKNOWN", 10:"SAT", 20:"UNSAT"}.get(returncode, "TIMEOUT" if timeout else "ERROR")
    if status == "UNSAT":
        assert counts == {"UNSAT":331}
    receipt = dict(started_utc=started, elapsed_seconds=elapsed, command=command,
                   returncode=returncode, wrapper_timeout=timeout, status=status,
                   input_sha256=info["input_sha256"],
                   normalized_ordinary_cnf_sha256=info["normalized_ordinary_cnf_sha256"],
                   log=str(log), log_sha256=digest(log), cube_counts=counts,
                   cube_results=[rows[k] for k in sorted(rows)], proof_written=False,
                   certificate_status="No proof certificate was requested. Individual UNSAT reports remain computational solver outcomes, not Lean-checked theorems.")
    if status == "SAT":
        receipt["independent_witness_check"] = validate_witness(output, meta)
    closed = [row["flag"] for row in rows.values() if row["status"] == "UNSAT"]
    receipt["reported_unsat_representative_flags"] = closed
    receipt["transpose_patterns_covered_by_reported_unsat"] = sorted({x for f in closed for x in (f, mapping[f]["transpose_flag"])})
    dest = ROOT / "incremental-331-c10000-t300-result.json"
    dest.write_text(json.dumps(receipt, indent=2)+"\n")
    print(json.dumps({k: v for k, v in receipt.items() if k not in ("cube_results", "reported_unsat_representative_flags", "transpose_patterns_covered_by_reported_unsat", "independent_witness_check")}, indent=2), flush=True)


if __name__ == "__main__":
    main()
