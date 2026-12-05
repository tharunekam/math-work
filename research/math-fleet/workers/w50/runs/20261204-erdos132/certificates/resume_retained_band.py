"""Resume a retained-root numerical band using only source-matched, axiom-audited prior modules."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work",type=Path);ap.add_argument("first",type=int);ap.add_argument("last",type=int)
    args=ap.parse_args();work=args.work.resolve();out=work/f"band{args.first}"
    src=Path(__file__).resolve().parent;raw=out/"source"
    log=work/f"band{args.first}-kernel.log"
    previous=log.read_text()
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("wrong Lean compiler")
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,work/"support"])))
    with log.open("a",buffering=1) as transcript:
        def note(msg):
            print(msg,flush=True);print(msg,file=transcript,flush=True)
        note("Resuming from independently audited source digests: "+version)
        for r in range(args.first,args.last+1):
            subprocess.run([sys.executable,str(src/"conditional_root.py"),str(r),str(raw),str(out),"--shared-pages"],check=True)
            for name in (out/f"ProjectionR{r}.order").read_text().splitlines():
                source=out/(name+".lean");orig=source.read_bytes();digest=hashlib.sha256(orig).hexdigest()
                identity=f"{digest} {name}.lean";passed=f"Axiom audit passed for {name}.lean"
                trace=out/(name+".log")
                if identity in previous and passed in previous and trace.is_file() and (out/(name+".olean")).is_file():
                    subprocess.run([sys.executable,str(src.parent/"checks/audit_lean_log.py"),str(source),str(trace)],check=True,stdout=subprocess.DEVNULL)
                    note("Reusing verified compiled source "+identity)
                    continue
                note(identity);command=["lean","-j1","-o",name+".olean",name+".lean"]
                note("+ "+" ".join(command))
                check=subprocess.run(command,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
                note(check.stdout.rstrip());trace.write_text(check.stdout);check.check_returncode()
                verdict=subprocess.check_output([sys.executable,str(src.parent/"checks/audit_lean_log.py"),str(source),str(trace)],text=True).strip()
                note(verdict)
        note(f"{args.last-args.first+1} original numerical roots verified; exit status 0")


if __name__=="__main__":
    main()
