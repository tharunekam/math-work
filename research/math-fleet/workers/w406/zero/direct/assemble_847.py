"""Split the original core arithmetic and 847 explicit proofs into importable modules."""
import argparse
from pathlib import Path
import re


def generate(project, output, proof_file, group_size):
    base = project / "research/math-fleet/workers/w114/runs/20261205-erdos1052-43-certificate/development/ZeroThree.lean"
    original = base.read_text()
    declarations = original[original.index("private def primList"):original.index("inductive Cert")]
    core = ('import Std\n\nlocal notation "ℕ" => Nat\n\n'
            'namespace MathFleet.W114.ZeroThree\n'
            + declarations
            + '\nabbrev nodeTest := checkNode\nabbrev successorList := genChildren\n'
              'end MathFleet.W114.ZeroThree\n')
    dest = Path(output)
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "Shared.lean").write_text(core)
    official = proof_file.read_text()
    start = official.index("-- State ")
    stop = official.index("theorem firstCut_valid")
    nodes = re.findall(r"(?ms)^-- State (\d+)\n(.*?)(?=^-- State |\Z)", official[start:stop])
    if [int(number) for number, _ in nodes] != list(range(846, -1, -1)):
        raise ValueError("the 847 states must be in reverse topological order")
    preceding = "Shared"
    for i in range(0, len(nodes), group_size):
        mod = f"Steps{i // group_size:02d}"
        ns = "MathFleet.W406.DirectFirstCut"
        chunk = (f"import {preceding}\nnamespace {ns}\nopen MathFleet.W114.ZeroThree\n"
                 "set_option maxRecDepth 32768\nset_option maxHeartbeats 10000000\n\n")
        for number, body in nodes[i:i + group_size]:
            chunk += f"-- State {number}\n" + body
        chunk += f"\n#print axioms valid{nodes[min(i+group_size, len(nodes))-1][0]}\n"
        if i + group_size >= len(nodes):
            chunk += official[stop:official.index(f"end {ns}", stop)] + "\n#print axioms firstCut_valid\n"
        chunk += f"end {ns}\n"
        (dest / (mod + ".lean")).write_text(chunk)
        preceding = mod


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repository", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("certificate", type=Path)
    p.add_argument("--group-size", type=int, default=48)
    args = p.parse_args()
    if args.group_size < 1:
        p.error("group size must be positive")
    generate(args.repository, args.output, args.certificate, args.group_size)
