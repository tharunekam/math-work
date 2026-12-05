"""Split the complete 39-site classification and its 359 physical implications for ordinary Lean."""
from collections import Counter
from functools import lru_cache
import gzip
import json
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
SMALL=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11]
CAP=SMALL.copy()
PIECES=[[]]+[[j] for j in range(1,18)]
for width in range(18,40):
    best=min(range(1,18),key=lambda j:(SMALL[j]+CAP[width-j],len(PIECES[width-j]),-j))
    CAP.append(SMALL[best]+CAP[width-best]);PIECES.append([best,*PIECES[width-best]])
TRIPLES=[[sum(1<<(i-k*d) for k in (1,2,3)) for d in range(1,i//3+1)] for i in range(39)]
LANES=24
OPEN='open FourTermInterval FourTermInterval.Extrema FourTermInterval.AffineCover Erdos142Interval90.AdjacentHalves'
CONTEXT='namespace Erdos142Interval90.Short78\n'+OPEN+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536\n'
END='end Erdos142Interval90.Short78\n'

def children(node):
    i,m,need=node
    if i==39 or need>CAP[39-i]:return None,None
    off=(i+1,m,need)
    on=None if any((m&t)==t for t in TRIPLES[i]) else (i+1,m|(1<<i),max(need-1,0))
    return off,on

def expression(node):
    i,m,need=node
    prior=[j for j in range(i-1,-1,-1) if m>>j&1]
    return f'classify caps words {39-i} {i} {prior} {m} {need} = true'

def frontier():
    roots=[]
    def walk(p):
        off,on=children(p)
        if p[0]==8 or off is None:roots.append(p);return
        walk(off)
        if on:walk(on)
    walk((0,0,21))
    return roots

def census(p,found):
    a,b=children(p)
    if not a:
        if p[0]==39 and p[2]==0:found.add(p[1])
        return 1
    return 1+census(a,found)+(census(b,found) if b else 0)

def make_plan():
    roots=frontier();actual=set();weights=[census(p,actual) for p in roots]
    words=json.loads((HERE/'words39.json').read_bytes())
    assert sorted(actual)==words and len(words)==359
    bins=[[] for _ in range(LANES)];loads=[0]*LANES
    for j,w in sorted(enumerate(weights),key=lambda x:-x[1]):
        lane=min(range(LANES),key=loads.__getitem__);loads[lane]+=w;bins[lane].append(j)
    def top(n):
        a,b=children(n)
        return 0 if n in roots else 1+top(a)+(top(b) if b else 0)
    return dict(roots=roots,bins=[sorted(b) for b in bins],loads=loads,weights=weights,
                nodes=sum(weights)+top((0,0,21)),positive=len(actual))

def write_base(build):
    text=(HERE/'Short78Base.lean.in').read_text()
    for k,obj in [('TARGET_WORDS',json.loads((HERE/'words39.json').read_bytes())),('CAP_TABLE',CAP),('PIECE_TABLE',PIECES)]:
        text=text.replace(k,str(obj))
    (build/'Short78Base.lean').write_text(text)

def render_front(index,p,build):
    stem=f'Short78Front{index:03}';leaves=[];joins=[]
    def as_proof(node):
        size,p,label=node
        if label:return label
        name=f'{stem}_L{len(leaves)}'
        leaves.append(f'theorem {name} : {expression(p)} := by decide +kernel')
        return name
    def walk(p):
        a,b=children(p)
        if not a:return (1,p,None)
        off=walk(a);on=walk(b) if b else None
        size=1+off[0]+(on[0] if on else 0)
        if size<=1250:return (size,p,None)
        lhs=as_proof(off)
        rhs='Or.inr '+as_proof(on) if on else 'Or.inl (by decide +kernel)'
        q=f'{stem}_J{len(joins)}'
        joins.append(f'private theorem {q} : {expression(p)} :=\n  fork {lhs} (Bool.or_eq_true_iff.mpr ({rhs}))')
        return (size,p,q)
    top=as_proof(walk(tuple(p)));parts=[]
    for i in range(0,len(leaves),22):
        n=stem+f'Part{i//22:03}';parts.append(n)
        (build/(n+'.lean')).write_text('import Short78Base\n'+CONTEXT+'\n\n'.join(leaves[i:i+22])+'\n'+END)
    header=''.join('import '+n+'\n' for n in parts)+CONTEXT
    (build/(stem+'.lean')).write_text(header+'\n\n'.join(joins)+f'\n\ntheorem {stem}_ok : {expression(p)} := {top}\n'+END)
    return parts+[stem]

def render_root(roots,build):
    ids={tuple(n):i for i,n in enumerate(roots)};joins=[]
    def walk(p):
        if p in ids:return f'Short78Front{ids[p]:03}_ok'
        a,b=children(p);left=walk(a);right='Or.inr '+walk(b) if b else 'Or.inl (by decide +kernel)'
        name=f'topJoin{len(joins)}'
        joins.append(f'private theorem {name} : {expression(p)} :=\n  fork {left} (Bool.or_eq_true_iff.mpr ({right}))')
        return name
    top=walk((0,0,21))
    src=''.join(f'import Short78Front{i:03}\n' for i in range(len(roots)))+CONTEXT+'\n\n'.join(joins)
    src+='''
theorem classified (s : Nat → Bool) (free : Free s 39) (large : 21 ≤ count s 0 39) :
    mask s 0 39 ∈ words := by
  have h := classify_sound (caps := caps) (targets := words) free (caps_sound free)
    39 0 [] 0 21 (by decide) (by simp) large ROOT
  simpa using h
#print axioms classified
'''.replace('ROOT',top)
    (build/'Short78Classified.lean').write_text(src+END)

def read_cases():
    with gzip.open(HERE/'physical39.jsonl.gz','rt') as g:cases=[json.loads(l) for l in g]
    assert [m for m,t in cases]==json.loads((HERE/'words39.json').read_bytes())
    for m,t in cases:
        assert t[0]=='l'
        _,den,rs=t;coeff=[0]*78;cost=0
        for a,d,w,c,v in rs:
            assert (w,c) in ((4,3),(12,8),(18,11),(24,14)) and 0<=a and d>0 and a+(w-1)*d<78 and v>0
            for x in range(a,a+w*d,d):coeff[x]+=v
            cost+=c*v
        y=m;n=((1<<39)-1)^m
        assert cost+sum(max(0,den-v) for i,v in enumerate(coeff) if not n>>i&1)<41*den+sum(max(0,v-den) for i,v in enumerate(coeff) if y>>i&1)
    return cases

def render_physical(lane,build):
    cases=read_cases()
    section=cases[len(cases)*lane//LANES:len(cases)*(lane+1)//LANES]
    name=f'Short78Physical{lane:02}'
    text='import Short78Base\n'+CONTEXT+f'namespace {name}\n'
    for i,(m,t) in enumerate(section):
        _,den,rows=t
        literals=','.join('⟨'+','.join(map(str,r))+'⟩' for r in rows)
        text+=f'''
private def cert{i} : Certificate := .dual {den} [{literals}]
private theorem cell{i} : ConditionalBranch bounds 78 40 (sites39 {m} true) (sites39 {m} false) :=
  branch_leaf cert{i} (by decide +kernel)

private theorem hit{i} {{s : Nat → Bool}} (free : Free s 78) (hm : mask s 0 39 = {m}) :
    count s 0 78 ≤ 40 :=
  cell{i} bounds_sound s free (fun _ h => known_site hm h) (fun _ h => known_site hm h)
'''
    words=[w for w,_ in section]
    text+=f'\ndef members : List Nat := {words}\ntheorem family : Family members := by\n  intro s free h\n'
    text+='  simp only [members,List.mem_cons,List.not_mem_nil,or_false] at h\n'
    text+='  rcases h with '+' | '.join(f'h{i}' for i in range(len(section)))+'\n'
    text+=''.join(f'  · exact hit{i} free h{i}\n' for i in range(len(section)))
    (build/(name+'.lean')).write_text(text+'#print axioms family\nend '+name+'\n'+END)
    return name

def final(build):
    names=[f'Short78Physical{i:02}' for i in range(LANES)]
    text='import Short78Classified\n'+''.join('import '+nm+'\n' for nm in names)+CONTEXT
    def merge(xs,terms):
        if len(xs)==1:return xs[0]+('.family' if terms else '.members')
        a=merge(xs[:len(xs)//2],terms);b=merge(xs[len(xs)//2:],terms)
        return f'(unite {a} {b})' if terms else f'({a} ++ {b})'
    text+=f'def allChecked : List Nat := {merge(names,False)}\n'
    text+='private theorem aligned : allChecked = words := by decide +kernel\n'
    text+=f'private theorem covers : Family allChecked := {merge(names,True)}\n'
    text+='''theorem upper78 : FourTermInterval.Endpoint.Upper 78 40 := by
  apply finish classified
  rw [←aligned]
  exact covers

theorem shorter_than_79 {n : Nat} (hn : n ≤ 78) : FourTermInterval.Endpoint.Upper n 40 :=
  FourTermInterval.Endpoint.shorter hn upper78

#print axioms upper78
#print axioms shorter_than_79
'''
    (build/'Short78Complete.lean').write_text(text+END)

if __name__=='__main__':
    p=make_plan();print('nodes',p['nodes'],'frontier',len(p['roots']),'max lane',max(p['loads']),flush=True)
    print('physical',len(read_cases()),flush=True)
    out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
    write_base(out);render_physical(0,out)
    root=min(range(len(p['weights'])),key=lambda i:abs(20000-p['weights'][i]))
    render_front(root,p['roots'][root],out)
    (out/'native-plan.json').write_text(json.dumps(p,indent=2)+'\n')
