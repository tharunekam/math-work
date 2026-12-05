"""Elaborate all width-33 certificates and the original progression 1,25,49,73."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "extrema"))
from check import BASE, COMPILER, PIN, audit, kernel
from generate_dense import generate

def main(prior, out):
    out.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output(["lean", "+"+PIN, "--version"], text=True).strip()
    assert COMPILER in version
    for name in ("IntervalSearch","SpanBounds","Extrema"):
        path, digest = BASE[name]
        raw = (prior/path).read_bytes()
        actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        assert actual == digest
        (out/(name+".lean")).write_bytes(raw)
        kernel(out,name)
    shutil.copyfile(HERE/"Dense33Base.lean",out/"Dense33Base.lean")
    kernel(out,"Dense33Base")
    report = generate(out, (HERE/"Dense33Complete.lean.in").read_text())
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda name: kernel(out,name), report["modules"]))
    kernel(out,"Dense33Complete")
    declarations = [("Dense33Complete","Erdos142Interval90.Dense33." + n)
                    for n in ("classified","forced","incompatible")]
    report.update(public_axioms=audit(out,"AuditDense33",declarations), compiler=version,
                  worker=os.environ["GITHUB_SHA"], exit_status=0,
                  source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(out.glob("*.lean"))})
    (out/"receipt.json").write_text(json.dumps(report,indent=2)+"\n")

if __name__ == "__main__":
    main(*(Path(s).resolve() for s in sys.argv[1:]))
