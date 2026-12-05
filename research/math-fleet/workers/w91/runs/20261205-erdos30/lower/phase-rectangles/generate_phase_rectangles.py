#!/usr/bin/env python3
"""Generate one bounded-kernel rectangle certificate from W91's archived prime rows."""
import argparse
import hashlib
import math
from pathlib import Path
from generate_phase_blocks import ARCHIVE_DIGEST, factors, order_trace, write


def pair(a):
    return f"({a[0]},{a[1]})"


def tree(xs,join):
    if len(xs)==1:
        return xs[0]
    middle=len(xs)//2
    return join(tree(xs[:middle],join),tree(xs[middle:],join))


def emit(row,group):
    q,p,k,h,t,n,u,v=row
    if p!=q or k!=1 or h or factors(q)!=[(q,1)] or not (u or v):
        raise ValueError("expected a nonzero prime-field phase")
    d=q+1
    b=math.isqrt(d-1)+1
    forms=[(1,0)]
    for j in range(b+1):
        x,y=forms[-1]
        forms.append((-n*y%q,(x+t*y)%q))
    dot=lambda x,y:(x[0]*y[0]+x[1]*y[1])%q
    start=(u,v)
    pieces=[]
    for offset in range(0,d,b):
        size=min(b,d-offset)
        for j in range(size):
            w=dot(forms[j],start)
            if w==1 or n*w%q==1:
                raise ValueError(f"marked joint-lap site at {offset+j}")
        end=(dot(forms[size],start),dot(forms[size+1],start))
        pieces.append((size,start,end))
        start=end
    if start!=(n*u%q,n*v%q) or n*start[0]%q==1:
        raise ValueError("failed scalar wrap or final point")
    m=q*q-1
    top,end=order_trace(q,t,n,m)
    if end!=(1,0):
        raise ValueError("invalid top power")
    cs=[]
    for ell,e in factors(m):
        tr,end=order_trace(q,t,n,m//ell)
        if end==(1,0):
            raise ValueError("invalid proper power")
        cs.append(f"  ⟨{ell},{e},{tr}⟩")
    lines=["import BosePhaseRectangles","import CertifiedPhasePrimeRows","",
           f"namespace W91.PhaseRectangle{q}","",
           "open W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows","",
           "set_option maxRecDepth 16000","",f"local instance : Fact (Nat.Prime {q}) := ⟨by decide⟩",
           f"private abbrev F := ZMod {q}",f"private abbrev Q := QuadraticAlgebra F (-{n}) {t}",
           "private def pt (a b : ℕ) : Q := ⟨a,b⟩",
           "private def baby : Array (State F) := #["+ ",".join(map(pair,forms))+"]",
           "private def c (i : ℕ) : State F := (baby[i]?).getD (0,0)","",
           "private def top : List (Bool × Q) := "+top,
           "private def cuts : List (Cut Q) := [",",\n".join(cs)+"]",""]
    gids=[]
    for j in range(0,len(pieces),group):
        grp=pieces[j:j+group]
        i=j//group
        gids.append(str(i))
        body=",".join(f"({size},{e[0]},{e[1]})" for size,_,e in grp)
        lines.extend([f"private def g{i} : List (ℕ × State F) := [{body}]",
              f"private theorem h{i} : piecesOK {b} ({n} : F) c {pair(grp[-1][2])} g{i} {pair(grp[0][1])} = true := by decide",""])
    groups=tree(["g"+i for i in gids],lambda x,y:f"({x} ++ {y})")
    good=tree(["h"+i for i in gids],lambda x,y:f"(piecesOK_join {x} {y})")
    lines.extend(["private def chunks : List (ℕ × State F) := "+groups,
            "",f"theorem window : ∀ i : Fin {2*d+1},",
            f"    (W91.BosePhaseWindow.states ({t} : F) {n} {u} {v} i.val).1 ≠ 1 := by",
            f"  have ht : piecesOK {b} ({n} : F) c {pair(start)} chunks ({u},{v}) = true :=",
            "    "+good,
            f"  have he : ({pair(start)} : State F) = scale ({n} : F) ({u},{v}) := by decide",
            "  rw [he] at ht",
            f"  exact avoid_of_rectangles {t} {n} {n} ({u},{v}) {d} {b} c chunks",
            "    (by decide) (by decide) (by decide) ht (by decide)","",
            f"theorem interval : {q} ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 ({m-2*d-1} : ℕ)) := by",
            f"  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) {m} top cuts",
            "    (by decide) (by decide) (by decide) (by decide) (by decide)",
            f"  exact W91.CertifiedPhaseWindow.interval_of_checks {q} (by decide) (ZMod.card {q})",
            f"    {t} {n} {u} {v} hc (by decide) {2*d+1} (by decide) window","",
            f"end W91.PhaseRectangle{q}",""])
    return "\n".join(lines), (b,len(forms),len(pieces),len(gids))

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("archive",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("prime",type=int,nargs="+")
    ap.add_argument("--blocks-per-check",type=int,default=4)
    args=ap.parse_args()
    raw=args.archive.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=ARCHIVE_DIGEST or args.blocks_per_check<1:
        ap.error("invalid archive or chunk size")
    data={row[0]:row for row in (tuple(map(int,l.split())) for l in raw.splitlines())}
    args.output.mkdir(parents=True,exist_ok=True)
    for q in args.prime:
        src,stats=emit(data[q],args.blocks_per_check)
        write(args.output/f"PhaseRectangle{q}.lean",src)
        print(f"p={q} width={stats[0]} forms={stats[1]} endpoints={stats[2]} independently_checkable_groups={stats[3]}")

if __name__=="__main__":
    main()
