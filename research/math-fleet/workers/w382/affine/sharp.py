"""Check original 90-position arithmetic progressions and render the two sharp prefix bounds."""
from collections import Counter
from pathlib import Path
import json
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"halves"))
from packed import ROOT,OPEN,OPTIONS,atoms,code,entries,key

def verify(cases):
    result=[]
    for case in cases:
        m,b,o,t=(case[k] for k in ('prefix','cap','suffix','certificate'))
        v=m|(o<<45);assert m.bit_count()==24 and v.bit_count()==b
        assert v<1<<90 and not any(v&(v>>d)&(v>>(2*d))&(v>>(3*d)) for d in range(1,30))
        stats=Counter()
        def visit(tree,yes,no):
            assert not yes&no
            if tree[0]=='s':
                _,i,l,r=tree;assert 0<=i<90 and not (yes|no)>>i&1
                stats['splits']+=1;visit(l,yes|1<<i,no);visit(r,yes,no|1<<i)
            else:
                _,den,rows=tree;c=[0]*90;rhs=0
                for a,d,w,cap,mult in rows:
                    assert d>0 and a>=0 and a+(w-1)*d<90 and mult>0 and {4:3,12:8,18:11,24:14}[w]==cap
                    for j in range(a,a+d*w,d):c[j]+=mult
                    rhs+=mult*cap
                rhs+=sum(max(0,den-x) for i,x in enumerate(c) if not no>>i&1)
                rhs-=sum(max(0,x-den) for i,x in enumerate(c) if yes>>i&1)
                assert den>=0 and rhs<(b+1)*den
                stats['leaves']+=1;stats['windows']+=len(rows)
        visit(t,m,((1<<45)-1)^m)
        result.append(dict(prefix=m,suffix=o,witness=v,maximum=b,**stats))
    return result

def generate(cases,out):
    out.mkdir(exist_ok=True,parents=True);stats=verify(cases)
    keys=set().union(*(entries(c['certificate']) for c in cases))
    ids,pages=atoms(keys,out,"ContiguousExtreme")
    bounds=[]
    for i,c in enumerate(cases):
        m,b,t=c['prefix'],c['cap'],c['certificate'];name=f'ContiguousExtreme{i}'
        lines=["import AdjacentBank"]+["import "+p for p in pages]+[f"namespace {ROOT}.{name}",OPEN,*OPTIONS]
        serial=0
        def walk(term,y,n):
            nonlocal serial
            if term[0]=='s':
                _,j,l,r=term
                first=walk(l,f"({j} :: {y})",n);second=walk(r,y,f"({j} :: {n})")
                rhs=f"branch_split {j} {first} {second}"
            else:
                _,den,rows=term;z=sum(code(key(r))*r[4] for r in rows)
                ws=",".join(f"(Atoms.{ids[key(r)]},{r[4]})" for r in rows)
                rhs=f"DigitCover.checked (d := {den}) (z := {z}) [{ws}] (by decide +kernel)"
            label=f"step{serial:03}";serial+=1
            lines.extend([f"private theorem {label} : ConditionalBranch bounds 90 {b} {y} {n} :=","  "+rhs])
            return label
        root=walk(t,f"(sites {m} true)",f"(sites {m} false)")
        lines += [f"theorem upper {{s : Nat → Bool}} (free : Free s 90) (hm : mask s 0 45 = {m}) :",
                  f"    count s 0 90 ≤ {b} :=",f"  {root} bounds_sound s free (fun _ h => on_sites hm h) (fun _ h => on_sites hm h)",
                  "#print axioms upper",f"end {ROOT}.{name}",""]
        (out/(name+".lean")).write_text("\n".join(lines));bounds.append(name)
    name="ContiguousSharp";ns=ROOT+"."+name
    lines=["import "+b for b in bounds]+[f"namespace {ns}",OPEN,*OPTIONS,
        "private def finiteFree (m : Nat) := ∀ a : Fin 90, ∀ d : Fin 30,",
        "  0 < d.val → a.val + 3*d.val < 90 →",
        "  ¬ (m.testBit a.val = true ∧ m.testBit (a.val+d.val) = true ∧",
        "      m.testBit (a.val+2*d.val) = true ∧ m.testBit (a.val+3*d.val) = true)",
        "private instance (m : Nat) : Decidable (finiteFree m) := by unfold finiteFree; infer_instance",
        "private theorem free_of_finite {m : Nat} (h : finiteFree m) : Free m.testBit 90 := by",
        "  intro a d hd hi h0 h1 h2 h3","  exact h ⟨a,by omega⟩ ⟨d,by omega⟩ hd hi ⟨h0,h1,h2,h3⟩"]
    for i,r in enumerate(stats):
        m,b,v=r['prefix'],r['maximum'],r['witness']
        lines += [f"theorem exact{i} : (∀ s : Nat → Bool, Free s 90 → mask s 0 45 = {m} → count s 0 90 ≤ {b}) ∧",
                  f"    (∃ s : Nat → Bool, Free s 90 ∧ mask s 0 45 = {m} ∧ count s 0 90 = {b}) := by",
                  f"  refine ⟨fun _ => ContiguousExtreme{i}.upper, ({v} : Nat).testBit, free_of_finite (by decide +kernel), ?_, ?_⟩ <;> decide +kernel",
                  f"#print axioms exact{i}"]
    lines += [f"end {ns}",""];(out/(name+".lean")).write_text("\n".join(lines))
    return pages+bounds+[name],stats

if __name__=='__main__':
    names,report=generate(json.loads((HERE/'contiguous-extrema.json').read_bytes()),Path(sys.argv[1]))
    print(json.dumps(dict(modules=names,fibers=report)))
