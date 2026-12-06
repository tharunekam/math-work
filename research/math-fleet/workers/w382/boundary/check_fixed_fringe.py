"""Check every physical early-tail inequality for the two complete 13-point contact tables."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
CENSUS=HERE.parent/"census"
sys.path.insert(0,str(CENSUS))
from native_project import configure
from forward_tables import lookup

SPACE="Erdos142Interval90.FixedFringe.Thirteen"


def run(build,prior,exe):
    stock,version,restore=configure(build,prior,exe)
    for root,path in [("MaskCapacity",CENSUS),("FixedFringe",HERE)]:
        shutil.copyfile(path/(root+".lean"),build/(root+".lean"))
    restore("FixedFringe")
    def kernel(name,deps,lines):
        data=["import "+d for d in deps]+["","namespace "+SPACE,"open FourTermInterval Erdos142Interval90.FixedFringe",
            "set_option maxHeartbeats 0","set_option maxRecDepth 131072",""]+lines+["","end "+SPACE,""]
        (build/(name+".lean")).write_text("\n".join(data),encoding="utf-8",newline="\n")
        stock.kernel(build,name)
        return name
    def balanced(xs,join):
        if len(xs)==1:
            return xs[0]
        mid=len(xs)//2
        return join(balanced(xs[:mid],join),balanced(xs[mid:],join))
    results=[]
    for demand,bound in [(19,5),(20,3)]:
        source=json.loads((HERE/f"matrix/closed-thirteen-{demand}.json").read_bytes())
        cases=source["cases"]
        assert len(cases)==(550 if demand==19 else 1)
        def board(c):
            right=int(f"{c['opposite']:045b}"[::-1],2)
            return (right<<45)+(c["tail"]<<22)
        def page(i):
            lines=[]
            names=[]
            for j,c in enumerate(cases[i:i+16],i):
                fixed=board(c)
                assert c["tail"].bit_count()==13 and c["opposite"].bit_count()==demand
                avail=c["left_availability"]
                reasons=[0]*22
                extra=[(a,d,m) for a,d,m in c["rows"] if m.bit_count()>1 and not (m & ~avail)]
                for a,d,m in c["rows"]:
                    if m.bit_count()==1:
                        assert m==1<<a and all((fixed>>(a+k*d))&1 for k in (1,2,3))
                        reasons[a]=d
                assert all(reasons[q] or (avail>>q)&1 for q in range(22))
                assert avail.bit_count()<=bound+1
                a,d=(0,0) if avail.bit_count()<=bound else extra[0][:2]
                name=f"c{demand}X{j}"
                lines.append(f"def {name} : Certificate := ⟨{fixed},{avail},{a},{d},fun j => "+
                             lookup("j",list(map(str,reasons)))+"⟩")
                names.append(name)
            name=f"section{demand}X{i//16}"
            lines += [f"def {name} : List Certificate := ["+",".join(names)+"]",
                f"theorem {name}OK : {name}.all (Certificate.check {bound}) = true := by decide +kernel"]
            return kernel(f"ThirteenR{demand}Page{i//16}",["FixedFringe"],lines)
        with ThreadPoolExecutor(max_workers=2) as pool:
            parts=list(pool.map(page,range(0,len(cases),16)))
        labels=[f"section{demand}X{j}" for j in range(len(parts))]
        selected=next(c for c in cases if c["early_maximum"]==bound)
        value=board(selected)+selected["one_maximizer"]
        assert all(not(value & (value>>d) & (value>>(2*d)) & (value>>(3*d))) for d in range(1,30))
        lines=[f"def cases{demand} : List Certificate := "+balanced(labels,lambda a,b:f"({a} ++ {b})"),
            f"theorem checked{demand} : cases{demand}.all (Certificate.check {bound}) = true := by",
            f"  unfold cases{demand}"]
        if len(labels)==1:
            lines += ["  exact "+labels[0]+"OK"]
        else:
            lines += ["  simp only [List.all_append, "+", ".join(l+"OK" for l in labels)+", Bool.and_self]"]
        lines += [f"theorem upper{demand} {{s : Nat → Bool}} (free : Free s 90) {{c : Certificate}} (member : c ∈ cases{demand})",
            f"    (present : ∀ j < 90, c.fixed.testBit j = true → s j = true) : count s 0 22 ≤ {bound} :=",
            f"  family free checked{demand} member present",
            f"theorem attained{demand} : ∃ s : Nat → Bool, Free s 90 ∧ count s 0 22 = {bound} ∧",
            f"    count s 22 23 = 13 ∧ count s 45 45 = {demand} :=",
            f"  ⟨Nat.testBit {value},free_board (by decide +kernel),by decide +kernel,by decide +kernel,by decide +kernel⟩"]
        root=kernel(f"ThirteenR{demand}Complete",parts,lines)
        names=[(root,SPACE+"."+base+str(demand)) for base in ("checked","upper","attained")]
        ax=stock.audit(build,f"AuditThirteenR{demand}",names)
        results.append(dict(opposite=demand,original_pairs=len(cases),bound=bound,witness=value,axioms=ax))
    receipt=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
                 cases=results,exit_status=0)
    (build/"closed-thirteen.receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)

if __name__=="__main__":
    run(*(Path(p).resolve() for p in sys.argv[1:4]))
