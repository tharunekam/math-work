"""Compile the bundled source tree in an existing pinned Mathlib/FormalConjectures environment."""
import argparse
import os
from pathlib import Path
import subprocess


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--source",type=Path,default=Path(__file__).resolve().parent/"native")
    parser.add_argument("--output",type=Path,default=Path("olean53"))
    parser.add_argument("--lean",default="lean")
    parser.add_argument("--target",default="FiniteCap52")
    parser.add_argument("--memory",type=int,default=1800)
    args=parser.parse_args()
    src=args.source.resolve()
    out=args.output.resolve()
    out.mkdir(parents=True,exist_ok=True)
    files={".".join(p.relative_to(src).with_suffix("").parts):p for p in src.rglob("*.lean")}
    seen=set()
    order=[]
    def depend(mod):
        if mod in seen:return
        seen.add(mod)
        for line in files[mod].read_text().splitlines():
            if line.startswith("import "):
                for child in line.split()[1:]:
                    if child in files:depend(child)
        order.append(mod)
    depend(args.target)
    env=os.environ.copy()
    env["LEAN_PATH"]=str(out)+os.pathsep+env.get("LEAN_PATH","")
    for mod in order:
        path=files[mod]
        obj=out/path.relative_to(src).with_suffix(".olean")
        obj.parent.mkdir(parents=True,exist_ok=True)
        print(mod,flush=True)
        subprocess.run([args.lean,"-j1",f"-M{args.memory}","-R",str(src),
                        "-o",str(obj),str(path)],cwd=src,env=env,check=True)


if __name__=="__main__":
    main()
