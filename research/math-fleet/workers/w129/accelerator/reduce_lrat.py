"""Convert the archived positive-H4 proof to the smaller database used by guided replay."""
import argparse
import gzip
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cert"))
from geometric_cnf import instance
from replay import replay

ORIGINAL = "0cd1a3ffc4dcd9d9f5bc843d78f00eba7cef0f20049523e3e4a982912bda1535"
REDUCED = "209e15d1ffdf3f08283a5bfb24c235f0ba3e3a37e987b660f9dbbf9145491505"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--drat-trim", required=True, type=Path)
    parser.add_argument("--lrat-check", required=True, type=Path)
    options = parser.parse_args()
    lrat = gzip.decompress(options.archive.read_bytes())
    if sha256(lrat).hexdigest() != ORIGINAL:
        raise ValueError("unexpected archived H4 certificate")
    with tempfile.TemporaryDirectory(dir=options.output.parent) as temporary:
        directory = Path(temporary)
        cnf = directory / "geometric.cnf"
        drat = directory / "core.drat"
        proof = directory / "backward.lrat"
        variables, clauses = instance()
        with cnf.open("w") as target:
            print("p cnf", len(variables), len(clauses), file=target)
            for _, clause in clauses:
                print(*clause, 0, file=target)
        with drat.open("w") as target:
            for line in lrat.decode().splitlines():
                words = line.split()
                end = words.index("0", 1)
                print(" ".join(words[1:end+1]), file=target)
        command = [str(options.drat_trim), str(cnf), str(drat), "-U", "-L", str(proof)]
        subprocess.run(command, check=True)
        replay(cnf, proof, options.output)
        subprocess.run([str(options.lrat_check), str(cnf), str(options.output)], check=True)
    if sha256(options.output.read_bytes()).hexdigest() != REDUCED:
        raise ValueError("the rebuilt trace differs from the checked H4 input")
    print("Reduced H4 LRAT SHA256", REDUCED)


if __name__ == "__main__":
    main()
