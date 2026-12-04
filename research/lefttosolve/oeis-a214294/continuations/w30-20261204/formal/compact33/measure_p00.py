"""Measure the W10 Lean table encoding on the actual checked p00 terminal certificate."""
import argparse
import hashlib
import io
import json
import lzma
from pathlib import Path
import zipfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def measure(archive, exporter_text):
    expected_zip = "59a9bc36759f78af25ab38475ad86763d64e43877910f878b6428c441d523de8"
    digest = hashlib.file_digest(archive, "sha256").hexdigest()
    assert digest == expected_zip
    archive.seek(0)
    with zipfile.ZipFile(archive) as packet:
        cnf = lzma.decompress(packet.read("p00.cnf.xz"))
        compressed = packet.read("p00.trim.lrat.xz")
        proof = lzma.decompress(compressed)
        receipt = json.loads(packet.read("p00.result.json"))
    assert receipt["status"] == "CHECKED_BRANCH_UNSAT" and receipt["checker"]["empty"]
    assert sha(cnf) == receipt["cnf_sha256"] == "f10d200dd6c20e797120c207c41191eac8d5f42795520cace4d7845825a68367"
    assert sha(proof) == receipt["proof_sha256"] == "d80c789f58dceeb9805b95947c9ebd9580b048629f17406059f2ba468b4531f0"
    assert sha(compressed) == receipt["compressed_proof_sha256"]
    namespace = {"__name__": "w10_export", "__file__": "export.py"}
    exporter_bytes = exporter_text.encode()
    blob = hashlib.sha1(b"blob " + str(len(exporter_bytes)).encode() + b"\0" + exporter_bytes).hexdigest()
    assert blob == "f5065093cfe6dcd2c4c3e343319a2a75d66a54d4"
    exec(compile(exporter_text, "export.py", "exec"), namespace)
    stream = io.BytesIO(cnf)
    _, _, variables, input_count = stream.readline().split()
    input_count = int(input_count)
    rows = [None]
    for line in stream:
        lits = tuple(map(int, line.split()))
        assert lits[-1] == 0
        rows.append(lits[:-1])
    assert len(rows) == input_count + 1
    derived = {}
    for line in io.BytesIO(proof):
        parts = list(map(int, line.split()))
        end = parts.index(0,1)
        i, lits, hints = parts[0], tuple(parts[1:end]), tuple(parts[end+1:-1])
        assert parts[-1] == 0 and i > input_count and all(0 < x < i for x in hints)
        derived[i] = (lits, hints)
    control_row = 213590
    control_lits, control_hints = derived[control_row]
    assert control_lits == (-3599,3721,4901)
    assert control_hints == (187688,187745,190061)
    control_inputs = [rows[i] for i in control_hints]
    assert control_inputs == [(-3599,-3723),(-3599,-3724),(3721,3723,3724,4901)]
    assert namespace["verify_rup"](control_lits, [0,1,2], control_inputs)
    control = {"source_derivation_id":control_row, "source_conclusion":control_lits,
               "source_hints":control_hints, "source_inputs":control_inputs}
    terminal = max(derived)
    assert derived[terminal][0] == ()
    stack, seen = [terminal], set()
    while stack:
        line = stack.pop()
        if line not in seen:
            seen.add(line)
            if line > input_count:
                stack.extend(derived[line][1])
    assert control_row in seen
    inputs = sorted(i for i in seen if i <= input_count)
    steps = sorted(i for i in seen if i > input_count)
    assert len(steps) == len(derived) == 14501
    # Give identical input clauses the same dense ID. All diagnostic row classes
    # are identified by their source DIMACS bytes; no side-35 primitive is substituted.
    unique, database, remap = {}, [], {}
    for i in inputs:
        lits = rows[i]
        if lits not in unique:
            unique[lits] = len(database)
            database.append(lits)
        remap[i] = unique[lits]
    m = len(database)
    packed_clauses, packed_hints = [], []
    for i in steps:
        lits, hints = derived[i]
        dense = [remap[h] for h in hints]
        assert namespace["verify_rup"](lits, dense, database), i
        idx = len(database)
        remap[i] = idx
        packed_clauses.append(namespace["pack_clause"](lits))
        packed_hints.append(namespace["pack_hints"](dense,idx))
        database.append(lits)
    learned = namespace["table"]("learned",packed_clauses).encode()
    hints = namespace["table"]("proofHints",packed_hints,m).encode()
    checks = namespace["checks"](m,len(steps))[0].encode()
    return {"physical_kernel_sample":control,"case":"q2552/p00","source_artifact_id":15877508811,"artifact_sha256":digest,
            "exporter_git_blob":blob,"cnf_sha256":sha(cnf),"cnf_variables":int(variables),
            "cnf_clauses":input_count,"proof_sha256":sha(proof),"trace_bytes":len(proof),
            "xz_bytes":len(compressed),"referenced_source_clause_ids":len(inputs),
            "unique_input_rows":m,"verified_reachable_rup_steps":len(steps),
            "lean_learned_table_bytes":len(learned),"lean_hint_table_bytes":len(hints),
            "lean_range_check_source_bytes":len(checks),"data_tables_bytes":len(learned)+len(hints),
            "data_tables_sha256":sha(learned+hints),"source_cap_bytes":524288,
            "scope":"Measurement of the specified table representation on the terminal p00 proof. Input tags, geometry, replay definitions and final theorem are additional source."}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("artifact",type=Path)
    parser.add_argument("w10_exporter",type=Path)
    args = parser.parse_args()
    with args.artifact.open("rb") as archive:
        print(json.dumps(measure(archive,args.w10_exporter.read_text()),indent=2))
