"""Seek a shorter q3443 certificate after independently validating corner-catalogue selectors."""
import argparse
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent),str(HERE.parent/"m5")]
import run_q3443 as common
from run_mincap6 import replay
from run_lower import run_solver
from corner_model import strengthen

PINNED_CNF="d210dda7ad914fa209ecc87d8c76c3d73733912d5d9dd6bf30ea53e3d2e02e76"
CATALOG=common.RUNS/"20261203T1455Z-new-math/packing35/source-audit/release-0937/projections-17.json"


def verify_all_cuts():
    original=common.FROZEN/"packing33/local-hole-cuts.json"
    lifted=common.WORK/"packing-computation/lift17/nw-masks.json"
    assert common.digest(original)=="2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662"
    assert common.digest(lifted)=="af1226c72798a25c1c290dc8e3d5280815309bfe9bedc0604721e649225d0754"
    masks=json.loads(original.read_text())+json.loads(lifted.read_text())
    assert len(masks)==60
    footprints=[]
    incident=[[] for i in range(1089)]
    for r,c,a,b in product(range(31),range(31),(0,2),(0,2)):
        cells=[33*(r+i)+c+j for i,j in product(range(3),repeat=2) if i==a or j==b]
        tag=len(footprints)
        assert len(cells)==5
        footprints.append(sum(1<<p for p in cells))
        for p in cells:
            incident[p].append(tag)
    assert len(set(footprints))==3844
    nodes=0
    def cover(required,occupied):
        nonlocal nodes
        nodes+=1
        if not required:
            return True
        choices=min(([k for k in incident[p] if not occupied&footprints[k]]
                     for p in required),key=len)
        return any(cover([q for q in required if not footprints[t]&(1<<q)],
                         occupied|footprints[t]) for t in choices)
    for mask in masks:
        for fr,fc in product((False,True),repeat=2):
            required=[33*(32-r if fr else r)+(32-c if fc else c) for r,c in mask]
            assert not cover(required,0)
    return {"base_masks":len(masks),"reflected_cuts":4*len(masks),"physical_placements":len(footprints),
            "exhaustive_nodes":nodes,"original_masks_sha256":common.digest(original),
            "lifted_masks_sha256":common.digest(lifted)}


def search():
    out=common.OUT
    out.mkdir(exist_ok=True)
    _,base,geometry=common.prepare()
    assert common.digest(base)==common.Q3443
    audit=out/"corner-audit.json"
    subprocess.run(["node",str(HERE/"verify_corner.mjs"),str(CATALOG),str(audit)],check=True,timeout=240)
    catalog=json.loads(CATALOG.read_text())
    encoded,groups=strengthen(base.read_bytes(),catalog)
    assert groups==json.loads((HERE/"groups.json").read_text())
    assert len(encoded)==2840002 and sha256(encoded).hexdigest()==PINNED_CNF
    cut_check=verify_all_cuts()
    cnf=common.WORK/"q3443-compact.cnf"
    cnf.write_bytes(encoded)
    common.copy_xz(cnf,out/"case.cnf.xz")
    bundle=Path("bundle")
    bundle.mkdir()
    for name,expected in [("trim.py","60f8cec8d5918a2fac6527ed1df71d7c224eaa8796006e909840ef9af33d330d"),
                          ("check_lrat.mjs","85148216448a5364afb1f22bdd297cf3298874fe4aa8476568bd3012bd586071")]:
        src=common.CHECKER/name
        assert common.digest(src)==expected
        shutil.copy2(src,bundle/name)
    status={"status":"STARTED","scope":"q3443 certificate-size experiment","whole_root_solved":False,
            "official_checked":False,"runner_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
            "attempt":os.environ["GITHUB_RUN_ATTEMPT"],"source_commit":"baff14066af3401d231f9ac785a589d1e6b4abf1",
            "source_catalogue_sha256":common.digest(CATALOG),"group_table_sha256":common.digest(HERE/"groups.json"),
            "closure_verifier_sha256":common.digest(HERE/"verify_corner.mjs"),
            "cnf_encoder_sha256":common.digest(HERE/"corner_model.py"),"prior_cnf_sha256":common.Q3443,
            "cnf_sha256":PINNED_CNF,"cnf_bytes":len(encoded),"variables":8621,"clauses":200046,
            "geometric_cuts":cut_check,"catalogue_closure":json.loads(audit.read_text()),
            "selectors_per_corner":52,"new_clauses_per_corner":199,"symmetric_placements_identified":False,
            "solver_commit":"f13d74439a5b5c963ac5b02d05ce93a8098018b8","solver_sha256":common.digest(common.CADICAL),
            "solver_version":subprocess.check_output([str(common.CADICAL),"--version"],text=True).strip(),
            "checker_sha256":common.digest(bundle/"check_lrat.mjs"),"trimmer_sha256":common.digest(bundle/"trim.py"),
            "prior_replayed_additions":1633204,"prior_trimmed_bytes":1229265417,"prior_xz_bytes":254767628}
    result=out/"compact-result.json"
    trace=out/"native.lrat.gz"
    log=out/"solver.log"
    command=[str(common.CADICAL),"--no-elim","--no-chrono","--seed=330703","--lrat","--no-binary",
             "-t","300",str(cnf),str(trace)]
    status["command"]=command
    common.save(result,status)
    try:
        start=time.monotonic()
        code=run_solver(command,log,300)
        status.update(solver_exit=code,elapsed_seconds=time.monotonic()-start,log_sha256=common.digest(log))
        if trace.exists():
            status.update(native_sha256=common.digest(trace),native_bytes=trace.stat().st_size)
        status["status"]={0:"UNKNOWN",10:"SAT_UNCHECKED",20:"UNSAT_UNCHECKED",124:"WALL_TIMEOUT",
                          -25:"FILE_LIMIT"}.get(code,"SOLVER_ERROR")
        common.save(result,status)
        if code==20:
            checked=replay(cnf,trace)
            status.update(**checked,status="CHECKED_BRANCH_UNSAT")
            status["xz_bytes_saved"]=status["prior_xz_bytes"]-checked["trim"]["xz_bytes"]
            status["replay_additions_saved"]=status["prior_replayed_additions"]-checked["checker"]["derived"]
        elif code==10:
            values={int(t) for line in log.read_text().splitlines() if line.startswith("v ")
                    for t in line[2:].split() if int(t)}
            assert {abs(v) for v in values}==set(range(1,8622)) and len(values)==8621
            witness=out/"witness.json"
            status.update(**common.check_witness(cnf,log,geometry,witness))
            uncovered=json.loads(witness.read_text())["uncovered"]
            permitted={tuple(t) for t in catalog}
            for flip in (False,True):
                pts=[(32-r,32-c) if flip else (r,c) for r,c in uncovered]
                pattern=tuple(sorted(64*r+c for r,c in pts if r<17 and c<17))
                assert pattern in permitted
            status["status"]="CHECKED_PHYSICAL_WITNESS"
        elif code in (0,124,-25):
            status["incomplete_trace"]=True
        else:
            raise RuntimeError(f"unexpected solver exit {code}")
    except Exception as exc:
        status["error"]=repr(exc)
        raise
    finally:
        common.save(result,status)
        print(json.dumps(status),flush=True)
        # These scratch decompressions can be recreated from the retained proof streams.
        for temp in (Path("raw.lrat"),Path("trim.lrat")):
            temp.unlink(missing_ok=True)


def split_stream(src, root, first_slot, part_bytes):
    length = src.stat().st_size
    original = common.digest(src)
    count = (length + part_bytes - 1) // part_bytes
    assert first_slot + count <= 20, "proof packaging bound exceeded"
    paths = [root / f"part-{i:02d}" for i in range(first_slot, first_slot + count)]
    # Preserve all bytes while bounding additional disk use by one part.
    # Copy each suffix, verify it on disk, then remove it from the source.
    with src.open("r+b") as source:
        for i in reversed(range(1, count)):
            offset = i * part_bytes
            source.seek(offset)
            expected = sha256()
            with paths[i].open("xb") as dst:
                while chunk := source.read(1024**2):
                    dst.write(chunk)
                    expected.update(chunk)
                dst.flush()
                os.fsync(dst.fileno())
            assert common.digest(paths[i]) == expected.hexdigest()
            source.truncate(offset)
    if paths:
        src.replace(paths[0])
    else:
        src.unlink()
    total = 0
    rebuilt = sha256()
    parts = []
    for path in paths:
        size = path.stat().st_size
        assert 0 < size <= part_bytes
        with path.open("rb") as src_part:
            while chunk := src_part.read(1024**2):
                rebuilt.update(chunk)
        parts.append({"file":path.name, "bytes":size, "sha256":common.digest(path)})
        total += size
    assert total == length and rebuilt.hexdigest() == original
    return {"bytes":length, "sha256":original, "parts":parts}


def package():
    out = common.OUT
    out.mkdir(exist_ok=True)
    root = Path("proof-parts")
    root.mkdir(exist_ok=True)
    ledger = {}
    slot = 0
    limit = 448 * 1024**2
    for name in ("trim.lrat.xz", "native.lrat.gz"):
        src = out / name
        if src.exists():
            ledger[name] = split_stream(src, root, slot, limit)
            slot += len(ledger[name]["parts"])
    logs={}
    for name in ("solver.log","solver-build.log","replay.log"):
        log=out/name
        if log.exists():
            length=log.stat().st_size
            meta={"bytes":length,"sha256":common.digest(log)}
            if length <= 512*1024:
                (out/(name+".excerpt")).write_bytes(log.read_bytes())
                meta["complete"]=True
            else:
                with log.open("rb") as src:
                    first=src.read(256*1024)
                    src.seek(-256*1024,2)
                    excerpt=first+b"\n[... omitted central bytes ...]\n"+src.read()
                (out/(name+".excerpt")).write_bytes(excerpt)
                meta["complete"]=False
            logs[name]=meta
    common.save(out/"diagnostics.json",logs)
    common.save(out/"proof-parts.json",{"streams":ledger,"part_limit_bytes":limit,
                "runner_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"]})
    with open(os.environ["GITHUB_OUTPUT"],"a") as dest:
        print(f"count={slot}",file=dest)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("mode",choices=["search","package"])
    args=parser.parse_args()
    (search if args.mode=="search" else package)()
