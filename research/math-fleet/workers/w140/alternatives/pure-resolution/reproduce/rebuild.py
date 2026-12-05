"""Rebuild and independently verify the credited W140 exact-parent certificate."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H1"
SOURCE_SHA = "e322753ddd468a7b8349e6031722a9769a06b7c26276e3758bee8d771c3c8116"
CNF_SHA = "d1939135d1676b9ff8f9244835f07ae21abd5bba9b851310dc0846d5adc47ffb"
RUP_SHA = "6c953ce4c34250355c5fa08722d06d1776c536517cb2d26632557e9709b26d19"
W134_SHA = "4e31a12d2047f75e11fbd19c1fa6a78209435042e5329cfbc4dc4a1a391dee71"

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--worker", type=Path, default=Path(__file__).resolve().parents[3])
    p.add_argument("--w93", required=True, type=Path)
    p.add_argument("--parent", required=True, type=Path)
    p.add_argument("--lrat-check", required=True, type=Path)
    p.add_argument("--output", required=True, type=Path)
    p.add_argument("--audit", required=True, type=Path)
    a = p.parse_args()
    tools = Path(__file__).resolve().parent
    worker = a.worker.resolve()
    pool = worker / "alternatives" / "rule-pool-8" / "reproduce"
    cert = worker / "certificate"
    trace = cert / "probing" / "seed18.lrat.gz"
    calculus = tools / "W134ResolutionCorrected.lean"
    if digest(calculus) != W134_SHA:
        raise ValueError("W134 calculus digest differs")
    env = dict(os.environ, PYTHONPATH=str(pool), PYTHONDONTWRITEBYTECODE="1")
    def run(script, *args, output=None):
        subprocess.run([sys.executable, str(script), *map(str, args)], env=env,
                       check=True, stdout=output)
    with tempfile.TemporaryDirectory() as root:
        root = Path(root)
        cnf = root / "source.cnf"
        explicit = root / "direct.lean"
        bases = root / "base.lean"
        parents = root / "parents.lean"
        final = root / "proof.lean"
        receipt = root / "direct.json"
        with cnf.open("wb") as out:
            run(cert / "geometric_cnf.py", output=out)
        if digest(cnf) != CNF_SHA:
            raise ValueError("DIMACS digest differs")
        run(cert / "render_w140.py", trace, explicit, "--w93", a.w93.resolve(), "--parent", a.parent.resolve())
        run(tools / "extract_bases.py", pool, cnf, trace, bases)
        run(tools / "encode.py", trace, parents, "--group", "8")
        run(tools / "assemble_pure.py", explicit, bases, parents, calculus,
            tools / "W140PureReplay.lean.in", final)
        if digest(final) != SOURCE_SHA:
            raise ValueError("emitted Lean source digest differs")
        with receipt.open("wb") as out:
            run(tools / "pure_replay.py", cnf, trace, a.lrat_check.resolve(),
                "--source", final, "--decoder", tools / "validate.py", output=out)
        result = json.loads(receipt.read_text())
        if result["recovered_lrat_sha256"] != RUP_SHA or result["checker_exit"] != 0:
            raise ValueError("source replay digest or C verdict differs")
        a.output.write_bytes(final.read_bytes())
        a.audit.write_bytes(receipt.read_bytes())
    print(f"{TARGET}: {SOURCE_SHA} ({a.output.stat().st_size} bytes)")
if __name__ == "__main__":
    main()
