"""Generate checked radix-coded geometric duals and their finite split proofs."""
from pathlib import Path
from corpus import load

ROOT="Erdos142Interval90.AdjacentHalves"
OPEN="open FourTermInterval FourTermInterval.AffineCover FourTermInterval.Extrema FourTermInterval.AffineCover.DigitCover"
OPTIONS=["set_option maxHeartbeats 0","set_option maxRecDepth 32768"]
def key(row):return tuple(row[:4])
def code(row):
    a,d,w,_=row
    return sum(1<<(32*(a+d*j)) for j in range(w))
def entries(tree):
    if tree[0]=="l":return set(map(key,tree[2]))
    return entries(tree[2])|entries(tree[3])

def atoms(keys,out,prefix,limit=24):
    ids={r:f"{prefix}A{i:04}" for i,r in enumerate(sorted(keys))}
    pages=[]
    for offset in range(0,len(ids),limit):
        part=list(ids.items())[offset:offset+limit]
        name=f"{prefix}Atoms{offset//limit:03}"
        src=["import AdjacentBase","import DigitCover","",f"namespace {ROOT}.Atoms",OPEN,*OPTIONS,""]
        for (a,d,w,b),label in part:
            value=code((a,d,w,b))
            src.extend([f"def {label} : Row 90 bounds :=",
                        f"  ⟨⟨{a},{d},{w},{b},1⟩,{value}, by decide +kernel, by decide +kernel⟩",""])
        src.extend([f"end {ROOT}.Atoms",""])
        (out/(name+".lean")).write_text("\n".join(src));pages.append(name)
    return ids,pages

def family(masks,cases,ids,atom_pages,out,name):
    src=["import AdjacentAssembly"]+["import "+i for i in atom_pages]
    ns=ROOT+"."+name
    src+=["",f"namespace {ns}",OPEN,*OPTIONS,""]
    members=[]
    for ordinal,m in enumerate(masks):
        cache=[]
        def walk(tree,yes,no):
            y="("+yes+")";n="("+no+")"
            if tree[0]=="s":
                _,i,left,right=tree
                a=walk(left,f"{i} :: {y}",no);b=walk(right,yes,f"{i} :: {n}")
                rhs=f"branch_split {i} {a} {b}"
            else:
                _,d,rows=tree
                total=sum(code(key(r))*r[4] for r in rows)
                ws=",".join(f"(Atoms.{ids[key(r)]},{r[4]})" for r in rows)
                rhs=f"DigitCover.checked (d := {d}) (z := {total}) [{ws}] (by decide +kernel)"
            label=f"tree{ordinal:02}_{len(cache):03}"
            src.extend([f"private theorem {label} : ConditionalBranch bounds 90 40 {y} {n} :=","  "+rhs,""])
            cache.append(label)
            return label
        cert=walk(cases[m],f"sites {m} true",f"sites {m} false")
        member=f"bound{ordinal:02}"
        src+=[f"private theorem {member} {{s : Nat → Bool}} (bs : BankSound bounds) (free : Free s 90)",
              f"    (hm : mask s 0 45 = {m}) : count s 0 90 ≤ 40 :=",
              f"  {cert} bs s free (fun _ h => on_sites hm h) (fun _ h => on_sites hm h)",""]
        members.append(member)
    src+=[f"def words : List Nat := {list(masks)}","theorem family : Family words := by",
          "  intro s bs free member","  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at member"]
    if len(masks)==1:src+=["  exact bound00 bs free member"]
    else:
        src+=["  rcases member with "+" | ".join("q"+str(i) for i in range(len(masks)))]
        for i,b in enumerate(members):src+=[f"  · exact {b} bs free q{i}"]
    src+=[f"#print axioms family",f"end {ns}",""]
    (out/(name+".lean")).write_text("\n".join(src))

def generate(cases,out,size=8,sample_only=False):
    out.mkdir(parents=True,exist_ok=True)
    masks=sorted(cases)
    if sample_only:
        masks=[min((len(t[2]),m) for m,t in cases.items() if t[0]=='l')[1]]
    prefix="AdjacentSample" if sample_only else "AdjacentPacked"
    keys=set().union(*(entries(cases[m]) for m in masks))
    ids,pages=atoms(keys,out,prefix)
    groups=[]
    for i in range(0,len(masks),size):
        name=prefix+f"Group{i//size:03}"
        family(masks[i:i+size],cases,ids,pages,out,name);groups.append(name)
    return pages,groups


if __name__=="__main__":
    import sys
    from pathlib import Path
    pages,groups=generate(load(Path(sys.argv[1]).read_bytes()),Path(sys.argv[2]),sample_only="--sample" in sys.argv)
    print(len(pages),len(groups))
