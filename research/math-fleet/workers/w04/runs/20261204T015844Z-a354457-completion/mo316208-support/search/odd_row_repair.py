"""Bounded SAT reassembly of balanced neutral rows with an actual odd low arm."""
from collections import defaultdict,Counter
from pathlib import Path
from itertools import combinations
from threading import Timer
import argparse,json,time,random
from paired_cap import geometry
from translated_sat import cycle_sets
from three_bridge import pole_table
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool
from pysat.solvers import Solver
here=Path(__file__).parent
C,base,bulk,O,I,templates=geometry(True,False)
center=9;primary=templates[center,1,True];prefix=base+primary
old=json.loads((here/'C181-paired-walk.json').read_text());HH=defaultdict(list)
for a,b in old['hh_edges']:HH[a+b].append((a,b))
rows=[];ids={};mO=[];mI=[];isodd=[];assert old['center']==center
def register(edges):
    es=tuple(sorted(map(tuple,edges)))
    if es in ids:return ids[es]
    j=len(rows);ids[es]=j;rows.append(es);mO.append(sum(1<<(a+52)for a,b in es));mI.append(sum(1<<(b+52)for a,b in es));isodd.append(any(min(e)<0 and min(e)%2 for e in es));return j
for l in (here/'C181-degree-frontier/rows.txt').read_text().splitlines()[1:]:
    k,n,*es=map(int,l.split())
    if k!=1:register(list(zip(es[::2],es[1::2])))
for rec in json.loads((here/'C181-odd-arms.json').read_text()):
    if center in rec['mandatory_centers']:register(rec['edges'])
def split(es):
    key=tuple(sorted(es))
    if key in ids:return[ids[key]]
    for k in range(3,len(es)-2):
        for g in combinations(key,k):
            if g in ids:return[ids[g]]+split(tuple(x for x in key if x not in g))
    assert not pole_table(es);return[register(es)]
initial=[j for es in HH.values()for j in split(es)]+[register(templates[tuple(k)])for k in old['optional_rows']]
highO={a for a in O if a>=0}-{a for a,b in primary};highI={b for b in I if b>=0 and b!=143}-{b for a,b in primary}
primeO=sum(1<<(a+52)for a,b in primary);primeI=sum(1<<(b+52)for a,b in primary)
def attempt(hold,score,seconds,rng):
    o=primeO;i=primeI
    for j in hold:o|=mO[j];i|=mI[j]
    avail=[j for j in range(len(rows))if not o&mO[j]and not i&mI[j]]
    rng.shuffle(avail);vpool=IDPool();flags={j:vpool.id()for j in avail};out=defaultdict(list);inc=defaultdict(list);cnf=[]
    for j,v in flags.items():
        for a,b in rows[j]:out[a].append(v);inc[b].append(v)
    if not any(isodd[j]for j in hold):cnf.append([v for j,v in flags.items()if isodd[j]])
    def amo(vs):
        if len(vs)>1:cnf.extend(CardEnc.atmost(vs,1,vpool=vpool,encoding=EncType.seqcounter).clauses)
    def side(vs,mask,H,holes):
        rem=[a for a in H if not (mask>>(a+52))&1];miss={a:vpool.id()for a in rem}
        if holes>len(rem):cnf.append([]);return miss
        for a in list(vs.keys()|set(rem)):
            terms=vs[a]+([miss[a]] if a in miss else[])
            if a in miss:cnf.append(terms)
            amo(terms)
        cnf.extend(CardEnc.equals(list(miss.values()),holes,vpool=vpool,encoding=EncType.seqcounter).clauses)
        return miss
    missing=side(out,o,highO,101-score);side(inc,i,highI,100-score)
    used={edge:j for j in hold for edge in rows[j]};fixed=bulk+prefix+[e for j in hold for e in rows[j]]
    with Solver(name='g4',bootstrap_with=cnf)as sat:
        stop=time.monotonic()+seconds;ncut=0
        while time.monotonic()<stop:
            tm=Timer(max(.01,stop-time.monotonic()),sat.interrupt);tm.start()
            try:yes=sat.solve_limited(expect_interrupt=True)
            finally:tm.cancel()
            if not yes:return ('UNSAT' if yes is False else'UNKNOWN'),None
            vv={v for v in sat.get_model()if v>0};new=[j for j,v in flags.items()if v in vv]
            own={e:j for j in new for e in rows[j]};cs=cycle_sets(fixed+list(own));terminal=None
            if not cs and score==100:
                terminal=next(a for a,v in missing.items()if v in vv);cs=cycle_sets(fixed+list(own)+[(terminal,143)])
            if cs:
                for c in cs:sat.add_clause([-flags[j]for j in {own[e]for e in c if e in own}]+([-missing[terminal]]if terminal is not None else[]))
                continue
            sel=list(hold)+new;direct=[e for j in sel for e in rows[j]]
            assert not pole_table(prefix+direct);fo=sum(b<0 for a,b in direct);assert fo==sum(a<0 for a,b in direct)and len(direct)-fo==score
            actual={'score':score,'center':center,'direct_edges':direct,'forward':fo,'high_high':len(direct)-2*fo,'cycle_sizes':[],'missing_out':sorted(highO-{a for a,b in direct}),'missing_in':sorted(({143}|highI)-{b for a,b in direct}),'selected_rows':sel,'odd_arms':sum(isodd[j]for j in sel)}
            if score==100:(here/'upper-candidate.json').write_text(json.dumps({'C':C,'edges':prefix+direct,'source':143,'sink':terminal})+'\n')
            return 'SAT',actual
    return 'UNKNOWN',None

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=130);p.add_argument('--each',type=float,default=3);p.add_argument('--out',type=Path,required=True);p.add_argument('--seed',type=int,default=1021);a=p.parse_args()
    bank=[(89,initial)];best=0;start=time.monotonic();rng=random.Random(a.seed);count=Counter();n=0
    while time.monotonic()-start<a.seconds:
        n+=1;s,current=rng.choice(bank[-20:]);rate=rng.choice([.35,.45,.55,.65,.7,.78]);pins=[j for j in current if rng.random()<rate]
        if n%4==0:target=90 if best<90 else best+1
        elif n%3==0:target=max(83,s-rng.randrange(2,6))
        else:target=max(84,min(max(s,best)+1,91)) if best<90 else best+1
        st,r=attempt(pins,target,min(a.each,max(.01,a.seconds-(time.monotonic()-start))),rng);count[st]+=1
        if r:
            bank.append((r['score'],r['selected_rows']))
            if r['score']>best:
                best=r['score'];a.out.with_suffix('.incumbent.json').write_text(json.dumps(r)+'\n');print('odd best',best,r['odd_arms'],r['forward'],flush=True)
                if best==100:break
    a.out.write_text(json.dumps({'best_odd':best,'best_even':89,'status':dict(count),'neighborhoods':n,'wall':time.monotonic()-start})+'\n')
