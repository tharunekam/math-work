"""Replay unrestricted eleven-row simplex minors for selected disjoint level-eight seed residues."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
GENERATOR_SHA = "cef9a3d12438ef06ec4bcca2240af50acadb965a0a9ce981ed7fb19bf9ef1da8"
AUDITOR_SHA = "749d68e97192c98cf5082672d6702bfd8a75f844c9b3dbe83e402e7a4cc67005"


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--generator", type=Path, default=ROOT.parent / "all-ground-order-ten" / "all_ground.cjs")
    parser.add_argument("--audit-source", type=Path, default=ROOT.parent / "middle-order-eleven" / "replay_all.cpp")
    parser.add_argument("--audit-binary", type=Path)
    parser.add_argument("--modulus", type=int, default=1024)
    parser.add_argument("parts", nargs="+", type=int)
    args = parser.parse_args()
    if args.modulus < 2 or len(set(args.parts)) != len(args.parts) or not all(0<=k<args.modulus for k in args.parts):
        raise ValueError("invalid seed residues")
    parent = args.generator.read_bytes()
    assert sha(parent) == GENERATOR_SHA and sha(args.audit_source.read_bytes()) == AUDITOR_SHA
    substitutions = [(b"order>10", b"order>11"), (b"expected order 8", b"expected supported order 8"),
                     (b"k===7&&mod>1", b"k===8&&mod>1")]
    source = parent
    for old,new in substitutions:
        assert source.count(old)==1
        source = source.replace(old,new)
    with tempfile.TemporaryDirectory() as temp:
        executable = args.audit_binary.resolve() if args.audit_binary else Path(temp)/"audit"
        if not args.audit_binary:
            subprocess.run(["g++","-std=c++20","-O3","-Wall","-Wextra","-Werror",str(args.audit_source),"-o",str(executable)],check=True)
        for k in args.parts:
            gen = subprocess.Popen(["node","--max-old-space-size=76","--max-semi-space-size=2","-","11",str(k),str(args.modulus)],
                                   stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            gen.stdin.write(source)
            gen.stdin.close()
            auditor = subprocess.run([str(executable)],stdin=gen.stdout,capture_output=True)
            gen.stdout.close()
            diag = gen.stderr.read().decode()
            status = gen.wait()
            if status or auditor.returncode:
                print(json.dumps({"error":k,"generator_exit":status,"audit_exit":auditor.returncode,"diagnostic":diag[-1200:]}),flush=True)
                continue
            out = auditor.stdout.decode()
            lines = out.splitlines()
            hist = list(map(int,lines[-2].split()[1:]))
            final = diag.splitlines()[-1].split()
            events = int(lines[-1].split()[1])
            assert int(lines[-3].split()[1]) == int(final[-1])
            assert sum(hist[5:]) == events == sum(line.startswith("exception ") for line in lines)
            record={"part":k,"modulus":args.modulus,"generator_exit":status,"auditor_exit":auditor.returncode,
                    "source_sha256":{"generator_parent":GENERATOR_SHA,"specialized_generator":sha(source),"replay_all.cpp":AUDITOR_SHA},
                    "examined":int(final[4]),"accepted":int(final[-1]),"histogram":hist,"uncapped_exceptions":events,
                    "generator_stderr":diag,"auditor_stdout":out}
            print(json.dumps(record),flush=True)


if __name__ == "__main__":
    main()
