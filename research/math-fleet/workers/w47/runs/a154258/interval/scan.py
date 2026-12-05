"""Resume full-interval verification using the existing bounded-memory prime sieve."""
import argparse
from pathlib import Path
import subprocess

from aggregate import row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary",type=Path)
    parser.add_argument("logs",type=Path)
    parser.add_argument("first_billions",type=int)
    parser.add_argument("last_billions",type=int)
    args = parser.parse_args()
    assert 100 <= args.first_billions < args.last_billions <= 1000
    args.logs.mkdir(parents=True,exist_ok=True)
    for end in range(args.first_billions+1,args.last_billions+1):
        lo,hi=(end-1)*10**9+1,end*10**9
        for parity in ("odd","even"):
            dest=args.logs/f"{end}b-{parity}.log"
            if dest.exists():
                row(dest,lo,hi,parity)
                continue
            result=subprocess.run([str(args.binary.resolve()),str(lo),str(hi),parity],
                                  capture_output=True,text=True)
            if result.returncode:
                dest.with_suffix(".investigate").write_text(result.stdout+result.stderr)
                raise SystemExit(result.returncode)
            pending=dest.with_suffix(".pending")
            pending.write_text(result.stdout)
            row(pending,lo,hi,parity)
            pending.replace(dest)
        print(end,flush=True)


if __name__ == "__main__":
    main()
