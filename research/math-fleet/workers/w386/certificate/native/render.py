"""Render exact ordered RUP rows as kernel-computable integer literals, with fresh source checks."""
from argparse import ArgumentParser
from gzip import open as gzopen
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

HERE=Path(__file__).resolve().parent
CERT=HERE.parent
sys.path.insert(0,str(CERT))
from central_search import SPLIT, TARGET, formula
from certify import replay


def balanced(items,combine):
    if len(items)==1:
        return items[0]
    mid=len(items)//2
    return combine(balanced(items[:mid],combine),balanced(items[mid:],combine),mid)


def select(pairs):
    if len(pairs)==1:
        return pairs[0][1]
    m=len(pairs)//2
    return f'(if q < {pairs[m][0]} then {select(pairs[:m])} else {select(pairs[m:])})'


def packed(row,width):
    value=1
    for x in reversed(row):
        if not 0<=x<1<<width:
            raise ValueError('invalid token')
        value=(value<<width)+x
    return value


def table(name,vals):
    groups=[]
    span=16
    for pos in range(0,len(vals),span):
        chunk=vals[pos:pos+span]
        lens=[v.bit_length() for v in chunk]
        offsets=[0]
        for l in lens:
            offsets.append(offsets[-1]+l)
        width=max(lens)
        stride=max(offsets).bit_length()
        if width*len(chunk)<=offsets[-1]+len(offsets)*stride:
            tag=width
            starts=[width*k for k in range(len(chunk))]
        else:
            if stride>=32:
                raise ValueError('oversized directory stride')
            tag=65536+stride+(sum(v<<(j*stride) for j,v in enumerate(offsets))<<5)
            starts=offsets
        word=sum(v<<s for v,s in zip(chunk,starts))
        for k,v in enumerate(chunk):
            if tag<65536:
                s,b=tag*k,tag
            else:
                stride=(tag-65536)%32
                cut=(tag-65536)>>(5+stride*k)
                s=cut%2**stride
                b=(cut>>stride)%2**stride-s
            if (word>>s)%(1<<b)!=v:
                raise ValueError('table encoding mismatch')
        groups.append((pos//span,f'({hex(tag)},{hex(word)})'))
    blocks=[]
    lines=[]
    for ix in range(0,len(groups),16):
        block=f'{name}Block{ix//16}'
        blocks.append((ix,f'{block} q'))
        lines.append(f'private def {block} (q : Nat) : Nat × Nat := '+select(groups[ix:ix+16]))
    lines+=[f'def {name}Read (i : Nat) : Nat :=','  let q := i >>> 4',
        '  let k := i &&& 15','  match '+select(blocks)+' with','  | (tag,word) =>',
        '    if tag < 65536 then (word >>> (tag*k)) % (1 <<< tag) else',
        '    let metaCode := tag-65536','    let stride := metaCode % 32',
        '    let offsets := metaCode >>> (5+stride*k)','    let mask := (1 <<< stride)-1',
        '    let start := offsets &&& mask','    let width := ((offsets >>> stride) &&& mask)-start',
        '    (word >>> start) % (1 <<< width)']
    return '\n'.join(lines)+'\n'


def input_rows(case):
    units,vs,src,cnf=formula(SPLIT,case)
    path=CERT/f'H{case}-core.lrat.gz'
    case_report=json.loads((CERT/f'H{case}-core.json').read_text())
    assert case_report['cnf_sha256']==sha256(cnf).hexdigest() and case_report['units']==list(map(list,units))
    audit=case_report['best']
    assert sha256(path.read_bytes()).hexdigest()==audit['gzip_sha256']
    db={i:c for i,(_,c) in enumerate(src,1)}
    learned=[]
    prem=set()
    with gzopen(path,'rb') as f:
        digest=sha256()
        for ln in f:
            digest.update(ln)
            ns=list(map(int,ln.split()))
            sep=ns.index(0,1);i=ns[0];c=tuple(ns[1:sep]);h=tuple(ns[sep+1:-1])
            assert ns[-1]==0 and (not learned or i>learned[-1][0]) and i>len(src)
            assert all(0<j<i for j in h)
            replay(c,h,db)
            db[i]=c; learned.append((i,c,h))
            prem.update(j for j in h if j<=len(src))
    assert digest.hexdigest()==audit['raw_sha256'] and not learned[-1][1]
    source=sorted(prem)
    ids=source+[i for i,_,_ in learned]
    index={v:k for k,v in enumerate(ids)}
    used=sorted({abs(x) for i in ids for x in db[i]})
    dense={v:k for k,v in enumerate(used)}
    rows=[[2*dense[abs(x)]+int(x>0) for x in db[i]] for i in ids]
    hints=[[index[j] for j in h] for _,_,h in learned]
    atoms=[]
    for i in used:
        kind,a,b,c=vs[i-1]
        atoms.append((4096 if kind=='auxiliary' else 0)+256*a+16*b+c)
    assert len(source)==audit['inputs'] and len(learned)==audit['retained']
    return units,atoms,rows,hints


def checks(items,group,make,op):
    lines=[];terms=[]
    for a in range(0,len(items),group):
        lines.append(make(items[a],len(items[a:a+group])))
        terms.append('block'+str(items[a]))
    return '\n'.join(lines)+'\n',balanced(terms,lambda l,r,_:'('+op+' '+l+' '+r+')')


def generate(case,out,measure_only=False,return_sources=False):
    units,atoms,rows,hints=input_rows(case)
    n=len(rows)-len(hints);last=len(rows)-1
    ns=f'W386Case{case}';geom=ns+'Geometry'
    lw=(2*len(atoms)-1).bit_length();hw=last.bit_length()
    data=table('lit',[packed(r,lw) for r in rows])+table('reason',[packed(r,hw) for r in hints])
    data+='''
def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x ≤ 1 then [] else (x % (1 <<< width)) :: unpack width n (x >>> width)
'''
    data+=f'def db (i : Nat) := unpack {lw} {max(map(len,rows))} (litRead i)\n'
    data+=f'def hints (i : Nat) := unpack {hw} {max(map(len,hints))} (reasonRead (i-{n}))\n'
    data+=(HERE/'Numeric.lean.in').read_text()
    mods={}
    data_name=f'Case{case}Data'
    mods[data_name]='import FiniteRules\n\nnamespace '+ns+'\n'+data+'end '+ns+'\n'
    probes=[n,n+1,(n+last)//2,last]
    probe=''.join(f'theorem sample{i} : rowOK {i} = true := by decide +kernel\n' for i in probes)
    mods[f'Case{case}Samples']='import '+data_name+'\nnamespace '+ns+'\n'+probe+'end '+ns+'\n'
    blocks,tree=checks(list(range(n,last+1)),32,lambda a,k:f'def block{a} := certify {a} {k}','merge')
    theorem=f'''theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l))
    (inputs : ∀ j, j < {n} → W93Rup.Satisfied p (db j)) : False := by
  have hx := W93Rup.replay (last := {last}) hop inputs (fun i lo hi => {tree}.down i lo (by omega)) {last} (by decide)
  have he : db {last} = [] := by decide +kernel
  rw [he] at hx
  obtain ⟨i,hi,_⟩ := hx
  simp at hi
'''
    mods[f'Case{case}Numeric']='import '+data_name+'\nnamespace '+ns+'\n'+blocks+theorem+'end '+ns+'\n'
    template=(HERE/'Geometry.lean.in').read_text().replace('W93Proof',ns).replace('W93Geom',geom)
    unitstr='['+','.join('((%d,%d,%d),%s)'%(a,b,c,str(t).lower()) for a,b,c,t in units)+']'
    shape=re.sub(r'(?s)(def units : List W40Rules.Unit := ).*?\n\n',lambda m:m[1]+unitstr+'\n\n',template)
    shape=shape.replace('ATOMS',','.join(map(str,atoms)))
    geomdata=f'Case{case}Geometry'
    mods[geomdata]='import '+data_name+'\n'+shape
    blocks,tree=checks(list(range(n)),40,lambda a,k:
        f'def block{a} : PLift (SourceSlice {a} {a+k}) := ⟨sourceChecked (n := {k}) (by decide +kernel)⟩','geoMerge')
    shapeproof=f'''def geoMerge {{a b c : Nat}} (l : PLift (SourceSlice a b)) (r : PLift (SourceSlice b c)) :
    PLift (SourceSlice a c) := ⟨sourceJoin l.down r.down⟩
{blocks}
theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h)
    (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by
  apply Classical.byContradiction
  intro hn
  apply {ns}.unsat (model h) (opposite h)
  exact fun i hi => sourceSound hp hn hu ({tree}.down i (Nat.zero_le i) hi)
'''
    sem=f'Case{case}Semantics'
    mods[sem]=f'import {geomdata}\nimport Case{case}Numeric\nnamespace {geom}\n'+shapeproof+'end '+geom+'\n'
    target='OMA.R_'+(TARGET+'.R1').replace('.','_')+'.H'+str(case)
    leaf=f'''theorem {ns}.solved : {target} := by
  apply W386Bridge.forCase{case}
  intro g hp base outer
  obtain ⟨h0, h1⟩ := base
  obtain ⟨h2, h3, h4, h5⟩ := outer
  apply {geom}.finiteOutcome g hp
  intro u hu
  simp only [{geom}.units, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
'''
    mods[f'Case{case}Conclusion']=f'import {sem}\nimport CanonicalAdapter\n\n'+leaf
    metrics={'case':case,'learned':len(hints),'premises':n,'variables':len(atoms),'modules':{
      k:{'bytes':len(v.encode()),'sha256':sha256(v.encode()).hexdigest()} for k,v in mods.items()}}
    if return_sources:
        return mods
    if not measure_only:
        out.mkdir(exist_ok=True,parents=True)
        for key,s in mods.items():
            (out/(key+'.lean')).write_text(s)
        (out/f'case{case}-manifest.json').write_text(json.dumps(metrics,indent=2)+'\n')
    return metrics


if __name__=='__main__':
    parser=ArgumentParser()
    parser.add_argument('case',type=int,choices=(1,2,3))
    parser.add_argument('out',type=Path)
    parser.add_argument('--measure-only',action='store_true')
    args=parser.parse_args()
    print(json.dumps(generate(args.case,args.out,args.measure_only)),flush=True)
