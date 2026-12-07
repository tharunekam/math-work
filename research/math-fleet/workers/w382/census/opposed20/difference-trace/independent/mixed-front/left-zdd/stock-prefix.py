"""Compile physical left membership using one table, 128 independent batches and a final join."""
import argparse
import importlib.util
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("left_zdd_emitter", HERE / "emit.py")
existing = importlib.util.module_from_spec(spec)
spec.loader.exec_module(existing)
TOTAL = 2**22
GROUP = 2**15


def combine(spans):
    lines = []
    while len(spans)>1:
        next_spans = []
        for i in range(0,len(spans),2):
            lo,mid,name = spans[i]
            if i+1 == len(spans):
                next_spans.append(spans[i])
                continue
            left,hi,other = spans[i+1]
            assert mid==left
            merged=f"prefixJoined{lo}_{hi}"
            lines.append(f"private theorem {merged} : ∀ p, {lo} ≤ p → p < {hi} → test p = true := MaskCapacity.combine {name} {other}")
            next_spans.append((lo,hi,merged))
        spans=next_spans
    return lines,spans[0][2]


def core(out):
    source=HERE/"PrefixCoverage.lean"
    if source.resolve() != (out/source.name).resolve():
        shutil.copyfile(source,out/source.name)
    return [*existing.data_modules(out),"PrefixCoverage",*existing.geometric_modules(out)]


def group(out,j,size):
    lo,hi=j*GROUP,(j+1)*GROUP
    names=existing.checked_pages(out,lo,hi,size,join=False)
    spans=[(a,min(a+size,hi),f"range{a}_{min(a+size,hi)}") for a in range(lo,hi,size)]
    lines,root=combine(spans)
    th=f"prefixChunk{j:03}"
    lines.extend([f"theorem {th} : ∀ p, {lo} ≤ p → p < {hi} → test p = true := {root}",
                  f"#print axioms {th}"])
    return [*names,existing.module(out,f"LeftPrefixChunk{j:03}",names,lines)]


def final(out):
    n=TOTAL//GROUP
    lines,root=combine([(j*GROUP,(j+1)*GROUP,f"prefixChunk{j:03}") for j in range(n)])
    lines+=["theorem all_physical_left {s : Nat → Bool} (free : Free s 45) (size : count s 0 45 = 21) : member (Extrema.mask s 0 45) = true :=",
            f"  covered (fun p h => {root} p (Nat.zero_le _) h) free size",
            "#print axioms all_physical_left"]
    return [existing.module(out,"LeftZddComplete",[f"LeftPrefixChunk{j:03}" for j in range(n)],lines)]


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("out",type=Path)
    mode=cli.add_mutually_exclusive_group(required=True)
    mode.add_argument("--core",action="store_true")
    mode.add_argument("--range",dest="group",type=int,choices=range(TOTAL//GROUP),metavar="0..127")
    mode.add_argument("--join",action="store_true")
    cli.add_argument("--size",type=int,default=512)
    args=cli.parse_args()
    assert args.size>0
    args.out.mkdir(parents=True,exist_ok=True)
    modules=core(args.out) if args.core else (final(args.out) if args.join else group(args.out,args.group,args.size))
    for name in modules:
        print(name)
