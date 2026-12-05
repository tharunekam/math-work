"""Run sharded, all-degree order-ten producers with exact native signed auditing."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=1)
    parser.add_argument("--modulus", type=int, default=8)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--auditor", type=Path)
    parser.add_argument("parts", nargs="*", type=int)
    args = parser.parse_args()
    parts = args.parts or list(range(args.modulus))
    if args.workers < 1 or not parts or len(set(parts)) != len(parts) or not all(0<=k<args.modulus for k in parts):
        raise ValueError("invalid shards")
    args.output.mkdir(parents=True, exist_ok=True)
    js, cpp = HERE / "all_ground.cjs", HERE / "audit.cpp"
    digests = {f.name: sha(f) for f in (js,cpp)}
    with tempfile.TemporaryDirectory(dir=args.output) as directory:
        auditor = args.auditor.resolve() if args.auditor else Path(directory) / "audit"
        if not args.auditor:
            subprocess.run(["g++","-std=c++20","-O3","-Wall","-Wextra","-Werror",str(cpp),"-o",str(auditor)],check=True)
        def run(k):
            g = subprocess.Popen(["node",str(js),"10",str(k),str(args.modulus)],stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            a = subprocess.run([str(auditor)],stdin=g.stdout,capture_output=True)
            g.stdout.close()
            stderr = g.stderr.read().decode()
            status = g.wait()
            if status or a.returncode:
                raise RuntimeError((k,status,a.returncode,stderr,a.stderr.decode()))
            stdout=a.stdout.decode()
            lines=stdout.splitlines()
            histogram=list(map(int,lines[-2].split()[1:]))
            events=[s for s in lines if s.startswith("exception ")]
            result=stderr.splitlines()[-1].split()
            if int(result[-1])!=int(lines[-3].split()[1]) or sum(histogram[5:])!=len(events) or int(lines[-1].split()[1])!=len(events):
                raise ValueError(("inconsistent counts",k))
            receipt={"part":k,"modulus":args.modulus,"generator_exit":status,"audit_exit":a.returncode,
                     "sha256":digests,"generator_stderr":stderr,"auditor_stdout":stdout,
                     "examined":int(result[4]),"accepted":int(result[-1]),"histogram":histogram}
            final=args.output/f"part-{k:02}.json"
            tmp=final.with_suffix(".partial")
            tmp.write_text(json.dumps(receipt,indent=2)+"\n")
            os.replace(tmp,final)
            print(f"part {k} candidates {receipt['examined']} signed squares {sum(histogram)} exceptions {len(events)}",flush=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
            for future in concurrent.futures.as_completed([pool.submit(run,k) for k in parts]):
                future.result()


if __name__ == "__main__":
    main()

