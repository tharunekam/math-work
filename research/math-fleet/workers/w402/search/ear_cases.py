"""Prove the finite matching alternatives for the off-path neighbors of a short geodesic."""
import argparse
from pathlib import Path


def choices(d, i=0, fixed=()):
    if i >= d:
        yield fixed
        return
    yield from choices(d,i+1,(*fixed,(i,False)))
    yield from choices(d,i+2,(*fixed,(i,True)))


def shape(d,fixed):
    pairs=dict(fixed)
    mask=sum(1<<i for i,v in fixed if v)
    groups=[]
    for i in range(d+1):
        if i and pairs.get(i-1,False):
            groups[-1].append(i)
        else:
            groups.append([i])
    labels=[("path",0),("path",d),*(("path",i) for i in range(1,d)),*(("ear",g[0]) for g in groups)]
    def term(k):
        return f"e.{k[0]} {k[1]}"
    xs="["+", ".join(term(k) for k in labels)+"]"
    lines=[f"private theorem shape{mask} {{V : Type*}} {{G : SimpleGraph V}} {{a b : V}} (e : PathEars G a b {d})"]
    for i,t in fixed:
        sign="=" if t else "≠"
        lines.append(f"    (h{i} : e.ear {i} {sign} e.ear {i+1})")
    lines[-1]+=f" : EarSeed G a b {d} {mask} := by"
    names=[]
    for i,x in enumerate(labels):
        for j,y in enumerate(labels[i+1:],start=i+1):
            name=f"neq{i}_{j}"
            names.append(name)
            goal=f"  have {name} : {term(x)} ≠ {term(y)} := "
            if x[0]==y[0]=="path":
                value=f"fun eq => (by decide : {x[1]} ≠ {y[1]}) (e.distinct {x[1]} (by decide) {y[1]} (by decide) eq)"
            elif y[0]=="ear" and x[0]=="path":
                value=f"(e.separate {y[1]} (by decide) {x[1]} (by decide)).symm"
            elif y[1] == x[1]+1:
                value=f"h{x[1]}"
            else:
                value=f"by\n    intro eq\n    have bound := (e.close {x[1]} (by decide) {y[1]} (by decide) eq).2\n    omega"
            lines.append(goal+value)
    lines += [f"  refine ⟨{xs},rfl,?_,?_,?_⟩",f"  · simp [{','.join(names)}]",
              f"  · change [e.path 0,e.path {d}] = [a,b]","    rw [e.left,e.right]","  · intro link member"]
    def pathlabel(i):
        return 0 if i==0 else 1 if i==d else i+1
    edges=[(pathlabel(i),pathlabel(i+1)) for i in range(d)]
    proofs=[f"e.step {i} (by decide)" for i in range(d)]
    for i in range(d+1):
        group=next(j for j,v in enumerate(groups) if i in v)
        edges.append((pathlabel(i),d+1+group))
        if groups[group][0]==i:
            proofs.append(f"e.attached {i} (by decide)")
        else:
            proofs.append(f"(by rw [h{i-1}]; exact e.attached {i} (by decide))")
    links="["+",".join(f"({u},{v})" for u,v in edges)+"]"
    lines += [f"    change link ∈ {links} at member","    simp only [List.mem_cons,List.not_mem_nil,or_false] at member",
              "    rcases member with "+" | ".join("rfl" for _ in edges)]
    for f in proofs:
        lines += [f"    · exact ⟨by decide,by decide,{f}⟩"]
    return "\n".join(lines)


def render(d):
    out=["import EarSeed","","namespace W402.EarCases"+str(d),"","open SimpleGraph",""]
    for fixed in choices(d):
        out += [shape(d,fixed),""]
    out += [f"theorem split {{V : Type*}} {{G : SimpleGraph V}} {{a b : V}} (e : PathEars G a b {d})",
            f"    (useCase : ∀ mask < {1<<d}, (mask &&& (2*mask)) = 0 → EarSeed G a b {d} mask → Dyadic G) : Dyadic G := by"]
    def branch(i,depth,fixed):
        pad="  "*depth
        if i>=d:
            m=sum(1<<j for j,value in fixed if value)
            args=" ".join(f"h{j}" for j,_ in fixed)
            return [pad+f"exact useCase {m} (by decide) (by decide) (shape{m} e {args})"]
        lines=[pad+f"by_cases h{i} : e.ear {i} = e.ear {i+1}"]
        for jump,value in [(2,True),(1,False)]:
            body=branch(i+jump,depth+1,(*fixed,(i,value)))
            body[0]=pad+"· "+body[0].lstrip()
            lines += body
        return lines
    out.append("  classical")
    out+=branch(0,1,())
    out+=["","end W402.EarCases"+str(d),""]
    return "\n".join(out)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("distance",type=int,choices=(2,3,4,5))
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    args.output.write_text(render(args.distance))
