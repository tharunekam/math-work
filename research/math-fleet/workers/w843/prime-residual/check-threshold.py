"""Check all rational cutoffs using the source and objects of the verified density theorem."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

worker, result = (Path(p).resolve() for p in sys.argv[1:])
prior = json.loads((result / "receipt.json").read_bytes())
if (prior["exit"] != 0 or len(prior["modules"]) != 5 or len(prior["axioms"]) != 7
        or "Fleet687.Ingham.window_above_451_over_701" not in prior["axioms"]
        or prior["mathlib"] != "0df444a360eaa60ab8c11dca51a86af692955474"
        or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in prior["lean"]):
    raise ValueError("missing original analytic window proof")
contract = {
    "PrimeWindows": ["Fleet687.PrimeWindows." + n for n in
                     ["natural_gap_of_window","natural_gap_of_epsilon","primorial_window_of_gap"]],
    "PrimeResidual": ["Fleet687.PrimeWindows.canonical_residual_iff_far"],
    "Threshold": ["Fleet687.Ingham." + n for n in
                  ["prime_gap_above_threshold","obstruction_forces_far_offset","canonical_residual_above_threshold","canonical_residual_at_rational_approximants"]],
}
sources = {
    "PrimeWindows": ("prime-windows","ba2f9c0602eb6e480969a1b327293cb0ddc776e24d4b10f594b84cad75fbca96"),
    "PrimeResidual": ("prime-residual","b67250d30d26c80dd7289c64bcf812aa9ba2107a3a29f8cff7a51a1dd1cc8186"),
    "Threshold": ("prime-residual","b340ee322901c7b30868179c6d316c2c23e754b7552fbf26bb55bfa215172e2e"),
}
out = result / "threshold"
out.mkdir()
source = out / "sources"
source.mkdir()
for name, (directory, digest) in sources.items():
    path = source / (name + ".lean")
    shutil.copyfile(worker / directory / path.name, path)
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError("input source differs: " + name)
(source / "modules.txt").write_text("\n".join(sources)+"\n", encoding="utf-8")
contract_file = out / "contract.json"
contract_file.write_text(json.dumps(contract, indent=2)+"\n", encoding="utf-8")
checker = worker / "finite-next/check.py"
raw = checker.read_bytes()
if sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != "9ff4ccb1d7adefbf26d46928973dde8ca140b359":
    raise ValueError("ordinary Lean checker differs")
subprocess.run([sys.executable,"-I",str(checker),str(source),str(result/"objects"),
                str(out),str(contract_file)],check=True)
final = json.loads((out / "success.json").read_bytes())
if final != {"modules":3,"exit":0,"theorems":8}:
    raise ValueError("incomplete threshold proof")
print(json.dumps({"density_theorems":7,"threshold_theorems":8,"exit":0},sort_keys=True),flush=True)
