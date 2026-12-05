"""Derive each short-distance case from one orientation of every path matching."""
import argparse
from pathlib import Path
from ear_cases import choices, shape


def mask_of(fixed):
    return sum(1<<i for i,v in fixed if v)


def reflect(d,mask):
    return sum(((mask>>i)&1)<<(d-i-1) for i in range(d))


def render(d):
    shapes={mask_of(f): f for f in choices(d)}
    reps=sorted(m for m in shapes if m<=reflect(d,m))
    out=["import ReverseEars", "", f"namespace W402.OrientedEars{d}", "", "open SimpleGraph", ""]
    for m in reps:
        out.extend([shape(d,shapes[m]),""])
    out.append("theorem suffice")
    for i,m in enumerate(reps):
        declaration=f"    (s{m} : SeededDistanceCase {d} {m})"
        if i==len(reps)-1:
            declaration += f" : ShortDistanceCase {d} := by"
        out.append(declaration)
    out.extend(["  classical", "  intro V _ G _ a b conn distance cap floor ordinary atA atB near",
                "  by_cases square : cycleGraph 4 ⊑ G", "  · exact ⟨2,by decide,square⟩",
                f"  obtain ⟨e⟩ := connected_path_ears G (uniqueCommon_of_no_square square) conn {d} distance floor ordinary"])
    def leaf(fixed):
        m=mask_of(fixed)
        r=reflect(d,m)
        target=min(m,r)
        args=[]
        symmetry="inl" if target==m else "inr"
        seed="e" if target==m else "e.reverse"
        actual=dict(fixed)
        for i,positive in shapes[target]:
            if target==m:
                args.append(f"h{i}")
                continue
            j=d-i-1
            if j in actual:
                assert actual[j]==positive
                args.append(f"h{j}.symm" if positive else f"(Ne.symm h{j})")
            else:
                assert not positive and j>0 and actual[j-1]
                args.append(f"(fun eq => (e.across_two {j-1} (by decide)) (h{j-1}.trans eq.symm))")
        return [f"exact unoriented_seed s{target} V G a b distance cap floor ordinary atA atB near",
                f"  (Or.{symmetry} (shape{target} {seed} {' '.join(args)}))"]
    def branch(i,depth,fixed):
        pad="  "*depth
        if i>=d:
            return [pad+s for s in leaf(fixed)]
        ans=[pad+f"by_cases h{i} : e.ear {i} = e.ear {i+1}"]
        for value,jump in [(True,2),(False,1)]:
            body=branch(i+jump,depth+1,(*fixed,(i,value)))
            body[0]=pad+"· "+body[0].lstrip()
            ans+=body
        return ans
    out+=branch(0,1,())
    out+=["",f"end W402.OrientedEars{d}",""]
    return "\n".join(out),reps


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("distance",type=int,choices=(2,3,4,5))
    p.add_argument("output",type=Path)
    a=p.parse_args()
    text,reps=render(a.distance)
    a.output.write_text(text)
    print(a.distance,reps,len(text.encode()))
