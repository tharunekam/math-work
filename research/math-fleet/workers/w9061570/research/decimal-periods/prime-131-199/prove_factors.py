"""Generate and independently check the prime certificates for every listed divisor table."""
import argparse
from ast import literal_eval
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "r2"))
from verify_order199_ecpp import verify, certify_small


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("directory", type=Path)
    ap.add_argument("--verify-only", action="store_true")
    args = ap.parse_args()
    dest = args.directory.resolve()
    dest.mkdir(parents=True, exist_ok=True)
    packet = json.loads((HERE / "table.json").read_text())
    factors = sorted({int(p) for table in packet["factorizations"].values() for p in table})
    assert len(factors) == len(set(factors)) == 70
    assert [str(p) for p in factors] == packet["distinct_factors"]
    proved, verdicts = set(), []
    for p in factors:
        if p < 2**64:
            certify_small(p, proved)
            verdicts.append({"prime": str(p), "method": "elementary or recursive Lucas"})
            continue
        path = dest / f"{p}.txt"
        if not args.verify_only and not path.exists():
            script = (f'default(parisizemax, 512000000);\nN={p};\nC=primecert(N);\n'
                      'if(!primecertisvalid(C), error("invalid generated certificate"));\n'
                      f'write("{p}.txt", C);\nquit(0);\n')
            subprocess.run(["gp", "-q"], input=script, cwd=dest, text=True, check=True)
        raw = path.read_bytes()
        links = verify(literal_eval(raw.decode()), p)
        verdicts.append({"prime": str(p), "method": "ECPP and recursively verified terminal Lucas",
                         "links": links, "certificate_sha256": sha256(raw).hexdigest()})
    assert len(verdicts) == 70 and len([x for x in verdicts if "links" in x]) == 32
    receipt = {"source_sha256": sha256((HERE / "table.json").read_bytes()).hexdigest(),
               "certificates": verdicts, "periods": sorted(map(int, packet["factorizations"])),
               "summary": packet["summary"]}
    (dest / "verified.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(packet["summary"]))


if __name__ == "__main__":
    main()
