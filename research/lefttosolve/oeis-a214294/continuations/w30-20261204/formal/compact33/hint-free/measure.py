"""Measure and independently validate a hint-free p00 certificate capsule."""
import argparse
import base64
import hashlib
import io
import json
import lzma
from pathlib import Path
import subprocess
import zipfile


def digest(b):
    return hashlib.sha256(b).hexdigest()


def varint(n):
    out = bytearray()
    while n >= 128:
        out.append(128 + n % 128)
        n //= 128
    out.append(n)
    return bytes(out)


def deltas(items):
    p = 0
    out = bytearray()
    for k in items:
        assert k >= p
        out.extend(varint(k-p))
        p = k
    return bytes(out)


def encode(ids, steps):
    out = bytearray(varint(len(ids)) + deltas(ids) + varint(len(steps)))
    for row in steps:
        codes = sorted(2*abs(lit)+(lit>0) for lit in row)
        assert len(codes) == len(set(codes))
        out.extend(varint(len(codes)))
        out.extend(deltas(codes))
    return bytes(out)


def decode(blob):
    src = iter(blob)
    def integer():
        shift, value = 0, 0
        while True:
            b = next(src)
            value += (b%128) << shift
            if b < 128:
                return value
            shift += 7
    def seek(n):
        prev, out = 0, []
        for _ in range(n):
            prev += integer()
            out.append(prev)
        return out
    ids = seek(integer())
    steps = []
    for _ in range(integer()):
        steps.append([v//2 if v%2 else -(v//2) for v in seek(integer())])
    assert next(src, None) is None
    return ids, steps


def read_artifact(path):
    with path.open("rb") as f:
        assert hashlib.file_digest(f, "sha256").hexdigest() == "59a9bc36759f78af25ab38475ad86763d64e43877910f878b6428c441d523de8"
        f.seek(0)
        with zipfile.ZipFile(f) as packet:
            cnf = lzma.decompress(packet.read("p00.cnf.xz"))
            proof = lzma.decompress(packet.read("p00.trim.lrat.xz"))
    assert digest(cnf) == "f10d200dd6c20e797120c207c41191eac8d5f42795520cace4d7845825a68367"
    assert digest(proof) == "d80c789f58dceeb9805b95947c9ebd9580b048629f17406059f2ba468b4531f0"
    base = [tuple(map(int, ln.split()[:-1])) for ln in cnf.splitlines()[1:]]
    records = {}
    for line in proof.splitlines():
        z = list(map(int, line.split()))
        j = z.index(0, 1)
        assert z[-1] == 0
        records[z[0]] = (z[1:j], z[j+1:-1])
    assert len(records) == 14501
    return base, records


def make_input(base, ids, steps):
    stream = io.StringIO()
    stream.write(f"8517 {len(ids)} {len(steps)}\n")
    for row in [base[i-1] for i in ids] + steps:
        ordered = sorted(row, key=lambda v: 2*abs(v)+(v>0))
        stream.write(str(len(row))+" "+" ".join(map(str, ordered))+"\n")
    return stream.getvalue().encode()


def independent_replay(reasons, database, m):
    steps, total = 0, 0
    for row in reasons.splitlines():
        target, *hints = map(int, row.split())
        assert target == -1 or target == m + steps
        denied = set() if target < 0 else set(database[target])
        for j, h in enumerate(hints):
            assert 0 <= h < (len(database) if target < 0 else target)
            open_lits = [lit for lit in database[h] if lit not in denied]
            if not open_lits:
                assert j+1 == len(hints)
                break
            assert len(open_lits) == 1
            denied.add(-open_lits[0])
        else:
            raise AssertionError("missing conflict")
        total += len(hints)
        if target < 0:
            return {"independent_checked_rows": steps, "independent_hint_references": total,
                    "independent_terminal_empty": True}
        steps += 1
    raise AssertionError("missing final empty derivation")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("archive", type=Path)
    ap.add_argument("reconstructor", type=Path)
    ap.add_argument("outdir", type=Path)
    args = ap.parse_args()
    args.outdir.mkdir(exist_ok=True)
    base, records = read_artifact(args.archive)
    ids = sorted({h for _, hints in records.values() for h in hints if h <= len(base)})
    seen = set()
    unique_ids = []
    for i in ids:
        clause = base[i-1]
        if clause not in seen:
            seen.add(clause)
            unique_ids.append(i)
    ids = unique_ids
    steps = [lits for lits, _ in records.values()]
    first_wire = encode(ids, steps)
    report = {"branch": "q2552/p00", "input_clause_count": len(base),
              "initial_selected_inputs": len(ids), "initial_learned_rows": len(steps),
              "initial_learned_literals": sum(map(len, steps)), "first_wire_bytes": len(first_wire),
              "first_wire_base64_bytes": len(base64.b64encode(first_wire)),
              "first_wire_sha256": digest(first_wire), "passes": []}
    report.update(artifact_id=15877508811,
                  artifact_sha256='59a9bc36759f78af25ab38475ad86763d64e43877910f878b6428c441d523de8',
                  cnf_sha256='f10d200dd6c20e797120c207c41191eac8d5f42795520cace4d7845825a68367',
                  trimmed_proof_sha256='d80c789f58dceeb9805b95947c9ebd9580b048629f17406059f2ba468b4531f0')
    exe = str(args.reconstructor.resolve())
    for cycle in range(32):
        run = subprocess.run([exe], input=make_input(base,ids,steps), capture_output=True, check=True)
        stat = json.loads(run.stderr)
        used = set(map(int, run.stdout.split()))
        m = len(ids)
        newids = [i for j, i in enumerate(ids) if j in used]
        nextsteps = [s for j, s in enumerate(steps, m) if j in used]
        if not nextsteps or nextsteps[-1]:
            nextsteps.append([])
        stat.update(pass_number=cycle, retained_inputs=len(newids),retained_rows=len(nextsteps))
        report["passes"].append(stat)
        same = newids == ids and nextsteps == steps
        ids, steps = newids, nextsteps
        if same:
            break
    wire = encode(ids,steps)
    decoded, ordered_steps = decode(wire)
    assert decoded == ids and all(set(a)==set(b) for a,b in zip(steps,ordered_steps,strict=True))
    final = subprocess.run([exe,"--reasons"],input=make_input(base,decoded,ordered_steps),
                           capture_output=True,check=True)
    report.update(json.loads(final.stderr))
    report.update(independent_replay(final.stdout, [base[i-1] for i in ids]+steps, len(ids)))
    report.update(final_inputs=len(ids),final_rows=len(steps),final_bytes=len(wire),
                  final_base64_bytes=len(base64.b64encode(wire)), final_sha256=digest(wire))
    (args.outdir/"p00.wire").write_bytes(wire)
    (args.outdir/"receipt.json").write_text(json.dumps(report,indent=2)+"\n")
    def source(i):
        return base[i-1] if i<=len(base) else records[i][0]
    controls = []
    for k in [3,16,64,128]:
        opts = [(i,l,h) for i,(l,h) in records.items() if len(h)==k and 0<len(l)<24 and len(set(h))==len(h)]
        if k==3:
            i,l,h=next(q for q in opts if q[0]==213590)
        else:
            i,l,h=min(opts,key=lambda q:sum(len(source(x)) for x in q[2]))
        idx=sorted(h)
        controls.append(dict(original_id=i,target=l,original_input_ids=idx,inputs=[source(j) for j in idx]))
    (args.outdir/"controls.json").write_text(json.dumps(controls,separators=(",",":"))+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="passes"},indent=2))


if __name__ == "__main__":
    main()
