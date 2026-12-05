"""Emit sparse ordinary Lean proofs for the 170 checked multipath historical terminals."""
import base64
import gzip
import hashlib
import io
import json
import sys
import tarfile
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
sys.path[:0] = [str(root), str(root / "sparse")]
from emit_sparse_case import lean_list, literal, make_rows
from residual_rup import read_inputs, replay
from verify import read_source
from emit_kernels import assemble


def certificates():
    files = [
        ("depth-three-original-certificates.tgz.b64", "0e535cbf310847a1bcf9cd47aadf855c4a9d6490c0b303ca487f7bfca087f0a7"),
        ("depth-six-additional-certificates.tgz.b64", "e3d60ae51a385e04358bb7e949e8c6e326e00ca8e930b4b92184249e3040cff8"),
    ]
    found = {}
    for filename, sha in files:
        raw = base64.b64decode((here/filename).read_bytes())
        assert hashlib.sha256(raw).hexdigest() == sha
        with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
            for entry in tar:
                if not entry.isfile() or not entry.name.endswith(".json.gz"):
                    continue
                data = json.loads(gzip.decompress(tar.extractfile(entry).read()))
                name = (data["cohort"], data["source_index"])
                assert name not in found
                found[name] = data
    assert len(found) == 170
    return [found[name] for name in sorted(found)]


def compact(record, geometry, original, lookup):
    cube = record["cube"]
    assert record["original_clauses"] == len(original)
    assert cube == lookup[record["cohort"]][record["source_index"]]
    steps = record["steps"]
    replay(original, cube, steps)
    cut = len(original) + len(cube)
    used = sorted({h for _, hs in steps for h in hs if h <= cut})
    translate = {h: i for i, h in enumerate(used, 1)}
    for k in range(1, len(steps)+1):
        translate[cut+k] = len(used)+k
    origins = [geometry[h-1][0] if h <= len(original) else
               ".guard " + literal(cube[h-len(original)-1]) for h in used]
    trace = ["("+lean_list(literal(v) for v in cl)+", "+
             lean_list(str(translate[h]) for h in hs)+")" for cl, hs in steps]
    chronological_guard = lean_list(literal(v) for v in reversed(cube))
    return f"  ⟨{chronological_guard}, {lean_list(origins)}, {lean_list(trace)}⟩"


def emit(out):
    original, frozen, _ = read_inputs(root / "inputs")
    geometry = make_rows()
    assert [tuple(row) for _, row in geometry] == original
    source = read_source()
    lookup = {"external":source["externally_reported_1098"],
              "siblings":json.loads((here/"remaining-siblings.json").read_bytes())}
    frozen_keys = {tuple(sorted(row["cube"])) for row in frozen}
    pending = {tuple(sorted(c)) for c in source["historical_pending_53"]}
    data = certificates()
    assert not any(tuple(sorted(r["cube"])) in frozen_keys | pending for r in data)
    out.mkdir(exist_ok=True, parents=True)
    for start in range(0, len(data), 5):
        n = start // 5
        records = ",\n".join(compact(r, geometry, original, lookup) for r in data[start:start+5])
        (out/f"HistoricalMulti{n:02d}.lean").write_text(f"""import HistoricalMultiCore

namespace Green17Bridge.Historical.Multi{n:02d}
open Green17Bridge.Sparse
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Multipath := [
{records}]

theorem provenance : entries.all Multipath.hasOrigins = true := by decide +kernel
theorem replays : entries.all Multipath.replays = true := by decide +kernel

def guards := entries.map Multipath.guard

theorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube :=
  exclude_multipath_group entries provenance replays

end Green17Bridge.Historical.Multi{n:02d}

#print axioms Green17Bridge.Historical.Multi{n:02d}.excludes
""")
    summary = assemble(34, "HistoricalMulti", "Multi", 170, "Green17Bridge.Historical.MultipathResults")
    (out/"HistoricalMultipath.lean").write_text(summary)
    return len(data)


if __name__ == "__main__":
    print("Generated ordinary source for", emit(Path(sys.argv[1])), "exact terminal guards.")
