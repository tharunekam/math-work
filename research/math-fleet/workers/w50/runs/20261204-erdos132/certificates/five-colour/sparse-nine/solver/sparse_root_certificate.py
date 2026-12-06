"""Explore small CNF refutations for fixed four-colour roots. The SAT solver is a producer."""
import itertools
import json
import sys
from pathlib import Path
from functools import lru_cache
from collections import Counter
import gzip
from pysat.solvers import Cadical195
from pysat.card import CardEnc
from pysat.formula import IDPool
E=list(itertools.combinations(range(9),2)); idx={e:i for i,e in enumerate(E)}
def col(x,y):
    return idx[(x,y) if x<y else (y,x)]
U=[i for i,(x,y) in enumerate(E) if y>=6]; lut={e:i for i,e in enumerate(U)}
def var(e,c):
    return 1+5*lut[e]+c
def norm(row):
    named={};return tuple(named.setdefault(c,len(named)) for c in row)
def relations(directory,small_path):
    roots=[];fn={}
    for line in (directory/'w50-models.tsv').read_text().splitlines():
        idx0,tag,s,word=line.split();s=int(s)
        if tag!='K' or s not in (4,5,6,7):continue
        w=tuple(map(int,word));p0=list(itertools.combinations(range(s),2))
        if s==6:roots.append(w)
        # Template-normalized row membership is sufficient for the producer.
        if s not in fn:fn[s]=set()
        pindex={tuple(sorted(e)):i for i,e in enumerate(p0)}
        for pi in itertools.permutations(range(s)):
            row=norm(w[pindex[tuple(sorted((pi[a],pi[b])))]] for a,b in p0)
            fn[s].add(bytes(row))
    return roots,fn
def initial(root,q):
    pool=IDPool(start_from=106);clauses=[]
    for e in U:
        v=[var(e,c) for c in range(5)]
        clauses.append(v);clauses+= [[-x,-y] for x,y in itertools.combinations(v,2)]
    old=Counter(root)
    for c in range(5):
        v=[var(e,c) for e in U];need=max(0,(1 if c in (4,q) else 10)-old[c])
        if need:clauses.extend(CardEnc.atleast(v,need,vpool=pool).clauses)
        if c==4:clauses.extend(CardEnc.atmost(v,3,vpool=pool).clauses)
    return clauses
SUB={n:[(sites,tuple(col(x,y) for x,y in itertools.combinations(sites,2))) for sites in itertools.combinations(range(9),n)] for n in range(4,8)}
PERM=[]
for p in itertools.permutations((6,7,8)):
    m=tuple(range(6))+p
    PERM.append({i:col(m[a],m[b]) for i,(a,b) in enumerate(E)})
class Sources:
    def __init__(self, catalogue, fewdist_path):
        sys.path.insert(0,str(fewdist_path));import fewdist
        self.fewdist=fewdist
        self.raw={};self.lookup={}
        for line in catalogue.read_text().splitlines():
            idx0,kind,s,raw=line.split();n=int(s)
            if kind!='F' or n>7:continue
            w=tuple(map(int,raw));can,order=self.canonical(w)
            if (n,can) in self.lookup:raise ValueError('duplicate obstruction')
            self.raw[int(idx0)]=w;self.lookup[n,can]=(int(idx0),order)
    @lru_cache(maxsize=64000)
    def canonical(self,w):
        f=self.fewdist; n=f.n_points(w);M=f.colour_matrix(w)
        return min((norm(M[p[i]][p[j]] for i,j in f.pairs(n)),tuple(p)) for p in f._orderings(M,n,False))
    @lru_cache(maxsize=64000)
    def match(self,w):
        can,order=self.canonical(norm(w));n=self.fewdist.n_points(w)
        match=self.lookup.get((n,can))
        if match is None:return None
        identifier,original=match
        sites=tuple(order[original.index(i)] for i in range(n));o=self.raw[identifier]
        x={};M=self.fewdist.colour_matrix(w)
        for (i,j),c in zip(self.fewdist.pairs(n),o):
            value=M[sites[i]][sites[j]]
            if x.setdefault(c,value)!=value:raise ValueError('wrong edge transport')
        if len(set(x.values()))!=len(x):raise ValueError('bad palette transport')
        for i in range(4):
            if i not in x:x[i]=next(c for c in range(5) if c not in x.values())
        return identifier,sites,tuple(x[i] for i in range(4))
def blockers(w,bank,source):
    result=[]
    def add(support,kind,sites,colours):
        partial=tuple(sorted((i,w[i]) for i in support if i in lut))
        result.append((partial,kind,sites,colours))
    for a,b in E:
        groups={}
        for x in range(9):
            if x not in (a,b):groups.setdefault((w[col(a,x)],w[col(b,x)]),[]).append(x)
        for vs in groups.values():
            for triple in itertools.combinations(vs,3):
                add((col(center,x) for center in (a,b) for x in triple),-1,(a,b)+triple,())
    impossible=[]
    for n in (4,5,6,7):
        for sites,cols in SUB[n]:
            mask=sum(1<<i for i in sites)
            if any(mask & z == z for z in impossible):continue
            u=tuple(w[c] for c in cols)
            if len(set(u))>4 or bytes(norm(u)) in bank[n]:continue
            match=source.match(u)
            if match is None:raise AssertionError(('missing primitive',sites,u))
            identifier,mapped,colsMap=match
            impossible.append(mask)
            add(cols,identifier,tuple(sites[i] for i in mapped),colsMap)
        if result and min(len(x[0]) for x in result)<=3:break
    return sorted(result,key=lambda x:(len(x[0]),x[0],x[1]))
def solve(root,q,bank,source,cap,out):
    sql=initial(root,q);solver=Cadical195(bootstrap_with=sql)
    learned={}; from_rel=Counter();seen=0;raw=[]
    while solver.solve():
        seen+=1; m={x for x in solver.get_model() if x>0}
        w=[-1]*36
        for e,c in zip([i for i in range(36) if i not in lut],root):w[e]=c
        for e in U:w[e]=next(c for c in range(5) if var(e,c)in m)
        local=blockers(w,bank,source)
        if not local:return seen,len(learned),str(from_rel),'UNBLOCKED',''.join(map(str,w))
        was=len(learned); admitted=0
        for cube,kind,sites,colsMap in local:
            if admitted>=12:break
            new=False
            for perm,p in zip(itertools.permutations((6,7,8)),PERM):
                renamed=tuple(sorted((p[e],c) for e,c in cube))
                if renamed in learned:continue
                mapping=tuple(range(6))+perm
                learned[renamed]=(kind,tuple(mapping[v] for v in sites),colsMap);new=True
                solver.add_clause([-var(e,c) for e,c in renamed])
            if new:
                raw.append((cube,kind,sites));from_rel[kind]+=1;admitted+=1
        if len(learned)==was:raise RuntimeError('model already blocked')
        if seen%100==0:print('iter',seen,'clauses',len(learned),'current',dict(from_rel),flush=True)
        if seen>=cap:return seen,len(learned),str(from_rel),'CAP',''
    all_count=len(learned)
    trimmed=Cadical195(bootstrap_with=sql)
    first=1+max((abs(lit) for clause in sql for lit in clause),default=105)
    numbered={}
    for j,(cube,witness) in enumerate(learned.items(),first):
        trimmed.add_clause([-j]+[-var(e,c) for e,c in cube])
        numbered[j]=(cube,witness)
    ids=list(numbered)
    for attempt in range(6):
        if trimmed.solve(assumptions=ids):raise AssertionError('failed reuse of UNSAT')
        reduced=list(trimmed.get_core() or ())
        if len(reduced)==len(ids):break
        ids=sorted(reduced)
    learned=dict(numbered[j] for j in ids)
    result={'unreduced':all_count,'root':root,'q':q,'rounds':seen,'entries':[{'cube':cube,'tag':w[0],'sites':w[1],'colours':w[2]} for cube,w in sorted(learned.items())]}
    out.write_bytes(gzip.compress((json.dumps(result,separators=(',',':'))+'\n').encode(),mtime=0))
    return seen,len(learned),dict(sorted(Counter(('circle' if w[0]<0 else len(source.raw[w[0]])) for w in learned.values()).items(),key=str)),'UNSAT'
if __name__=='__main__':
    directory=Path(sys.argv[1]);roots,banks=relations(directory,None)
    source=Sources(directory/'w50-models.tsv',Path(sys.argv[2]).resolve())
    catalogue={t[3]:(int(t[0]),t) for line in (directory/'w50-models.tsv').read_text().splitlines() if (t:=line.split())[1:3]==['K','6']}
    for i in range(int(sys.argv[3]),int(sys.argv[4])):
        rawroot=roots[i]
        identifier=int(catalogue[''.join(map(str,rawroot))][0]);assert identifier==5359+i
        for q in range(4):
            out=directory/f'certified-obstructions-{5359+i}-{q}.json.gz'
            result=solve(rawroot,q,banks,source,int(sys.argv[5]),out)
            print('root',5359+i,'q',q,result,flush=True)
