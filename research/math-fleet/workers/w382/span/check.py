"""Compile the interval padding, overlap and exact-span reduction with stock Lean."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "extrema"))
from check import BASE, COMPILER, PIN, audit, kernel
from generate_dense import generate

def main(prior, out):
    out.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output(["lean", "+" + PIN, "--version"], text=True).strip()
    assert COMPILER in version
    for name, blob in {
        "IntervalSearch": "1bbbe429f44a6dda2b5e2012ffb5fef9845e069d",
        "SpanBounds": "c668dac475b0d8d28a563153d86c74aa5e26c02e",
        "EndpointReduction": "8b4a9f53d32faa50ff881fcb58d35bc3b971a08d",
        "IntervalMonotone": "0b9c300690d11d293cd8675eb836c66df7515be0",
    }.items():
        raw = (prior / (name + ".lean")).read_bytes()
        assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == blob
        (out / (name + ".lean")).write_bytes(raw)
        kernel(out, name)
    for name in ("Parity", "Orientation", "SpanReduction"):
        source = (HERE if name == "SpanReduction" else HERE.parent / "lean") / (name + ".lean")
        shutil.copyfile(source, out / source.name)
        kernel(out, name)
    decls = [("SpanReduction", "Erdos142Interval90.SpanReduction." + name)
             for name in ("initial_cap_shorter", "overlap_profile", "upper77", "stitch")]
    name = "Extrema"
    path, digest = BASE[name]
    raw = (prior / path).read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == digest
    (out/(name+".lean")).write_bytes(raw)
    kernel(out,name)
    shutil.copyfile(HERE/"Dense33Base.lean", out/"Dense33Base.lean")
    kernel(out,"Dense33Base")
    generated = generate(out,(HERE/"Dense33Complete.lean.in").read_text())
    for name in generated["modules"] + ["Dense33Complete"]:
        kernel(out,name)
    shutil.copyfile(HERE/"FromDense33.lean",out/"FromDense33.lean")
    kernel(out,"FromDense33")
    decls.extend(("FromDense33","Erdos142Interval90.SpanReduction."+nm)
                 for nm in ("upper78","up_to78","remaining_twelve"))
    receipt = dict(compiler=version, worker=os.environ["GITHUB_SHA"], exit_status=0,
                   public_axioms=audit(out, "AuditSpan", decls),
                   sources={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(out.glob("*.lean"))})
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

if __name__ == "__main__":
    main(*(Path(s).resolve() for s in sys.argv[1:]))
