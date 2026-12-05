"""Verify the generator and independent complete replay cover the same 924 branches."""
import hashlib
import json
from pathlib import Path
import sys

folder = Path(sys.argv[1])
here = Path(__file__).resolve().parent
def sha(data):
    return hashlib.sha256(data).hexdigest()

def read_rows(name):
    rows = [list(map(int,line.split())) for line in (folder/name).read_text().splitlines()]
    assert len(rows) == len({r[0] for r in rows}) == 924
    return {r[0]:r[1:] for r in rows}

generated = read_rows("lane-counts.txt")
verified = read_rows("vector-replay.txt")
paths = json.loads((folder/"paths.json").read_text())
assert set(generated) == set(verified) == set(map(int,paths))
binding = hashlib.sha256()
rows = []
for k in sorted(generated):
    splits, terminals, forced, depth = generated[k]
    width,sweeps,survivors = verified[k]
    data = (folder/"traces"/str(k)).read_bytes()
    assert splits+1 == width == terminals == data.count(255)
    assert len(data) == 2*width-1 and survivors == 0 and 0 < sweeps <= 219
    binding.update(f"{k} {sha(data)}\n".encode())
    rows.append([k,splits,width,forced,depth,sweeps])
result = {"scope":"Complete native geometric search and separate terminal-cube replay on the p=118 child",
          "source_board_sha256":"8fd743d6b97aa4e1c9a85f3a17219b579a653c91c74b922bcc36afcb34d6ff15",
          "source_files_sha256":{f:sha((here/f).read_bytes()) for f in [
              "recover_states.py","export_traces.cpp","verify_cubes.cpp","summarize_all.py"]},
          "total_residuals":len(rows), "terminal_cubes":sum(x[2] for x in rows),
          "binary_splits":sum(x[1] for x in rows), "forced_moves_in_search":sum(x[3] for x in rows),
          "maximum_search_depth":max(x[4] for x in rows),"maximum_simultaneous_sweeps":max(x[5] for x in rows),
          "zero_survivors_for_all_residuals":True,
          "trace_index_sha256":binding.hexdigest(),"inputs_sha256":{n:sha((folder/n).read_bytes()) for n in [
              "paths.json","states.txt","raw-pins.txt","lane-counts.txt","vector-replay.txt"]},
          "columns":["archived_number","binary_splits","terminal_cubes","forced_moves","maximum_search_depth","simultaneous_sweeps"],
          "results":rows}
(here/"full-native.json").write_text(json.dumps(result, separators=(",",":"))+"\n")
print({k:v for k,v in result.items() if k not in ["results","inputs_sha256","source_files_sha256"]})
