"""Zero-cost lower forest search for an exact translated packet and optional upper cap."""
from collections import defaultdict
from fractions import Fraction
from math import lcm
from pathlib import Path
import argparse
import json
import subprocess

HERE=Path(__file__).resolve().parent
START=-1
FINISH=-2

def check(ok,message):
    if not ok:raise ValueError(message)

def arc_cost(es):
    return sum((Fraction(1,x*x-y*y)for x,y in es),Fraction())

def succ(es):
    g={};seen=set()
    for x,y in es:
        check(x not in g and y not in seen and x!=y,f'invalid edge slots at {(x,y)}')
        g[x]=y;seen.add(y)
    return g

class Period:
    def __init__(self,p,es):
        self.p=p;self.es=[tuple(e)for e in es]
        check(type(p)is int and p>0 and len(self.es)==p,'need p directed edges')
        check(all(len(e)==2 and all(type(x)is int for x in e) and e[0]!=e[1] for e in self.es),'invalid packet edge')
        self.out={a%p:(a,b)for a,b in self.es};self.inc={b%p:(a,b)for a,b in self.es}
        check(len(self.out)==len(self.inc)==p,'packet must cover each incoming and outgoing residue')
        poles=defaultdict(Fraction)
        for a,b in self.es:poles[a+b]+=Fraction(1,a-b)
        check(not any(poles.values()),'packet is not translation neutral')
        self.orbits=[];self.loc={}
        for r in range(p):
            if r in self.loc:continue
            path=[];z=r
            while z%p not in self.loc:
                self.loc[z%p]=(len(self.orbits),z);path.append(z);z,_=self.step(z,True)
            check(z%p==r,'residue map fails to close')
            w=(z-r)//p;check(w!=0,'zero-winding tour gives finite frozen cycles')
            self.orbits.append((r,w,path))
        self.spin=lcm(*(abs(w)for _,w,_ in self.orbits))
        self.minphase=1-min(z for e in self.es for z in e)

    def step(self,z,forward):
        a,b=(self.out if forward else self.inc)[z%self.p]
        return (z+b-a,(z-a)//self.p) if forward else (z+a-b,(z-b)//self.p)

    def holes(self,t):
        check(t>=self.minphase,'a frozen packet label is nonpositive')
        return tuple({z for e in self.es for z in range(t+e[k]-self.p,0,-self.p)}for k in (0,1))

    def cuts(self,t,ho,hi):
        down={};up={}
        for oid,(r,w,path) in enumerate(self.orbits):
            q=max([0]+[(x-t-self.loc[(x-t)%self.p][1])//self.p for x in ho|hi if self.loc[(x-t)%self.p][0]==oid])
            q=max(q,max((self.out[z%self.p][0]-z)//self.p for z in path))+3*abs(w)+2
            q=((q+abs(w)-1)//abs(w))*abs(w)
            for j in range(abs(w)):
                key=f"{'up' if w>0 else 'down'}{r}.{j}"
                (up if w>0 else down)[key]=t+r+self.p*(q+j)
        return down,up

    def lift(self):
        p=self.p;L=self.spin;W=p*L;seams={};th={}
        for r,w,path in self.orbits:
            k=len(path)*L//abs(w)
            for j in range(abs(w)):
                z=r+p*j;vs=[];js=[]
                for _ in range(k):
                    vs.append(z);z,q=self.step(z,w>0);js.append(q)
                check(z==vs[0]+W,'winding translation failed')
                def at(i):return vs[i%k]+W*(i//k)
                last=max(i+k*((-1-q)//L) for i,q in enumerate(js))
                x=at(last+1);y=at(last+2);word=[at(i)for i in range(last+2,last+2+k)]
                seams[(x,y) if w>0 else (y,x)]=word if w>0 else word[::-1]
                for z in word:
                    check(z%W not in th,'fresh labels collide');th[z%W]=z
        check(len(th)==W,'fresh labels miss a residue')
        def move(z):return z+W if z>=th[z%W] else z
        vs=[z for e in self.es for z in e]
        cut=1+max(j+L*((th[(p*j+v)%W]-1-(p*j+v))//W) for j in range(L)for v in vs)
        def edges(j):return [(p*j+a,p*j+b)for a,b in self.es]
        check(cut>=0 and all(move(z)==z for j in range(-L,0)for e in edges(j)for z in e),'incorrect lower thresholds')
        check(all(move(z)==z+W for j in range(cut,cut+L)for e in edges(j)for z in e),'incorrect upper thresholds')
        old={e for j in range(cut)for e in edges(j)};check(set(seams)<=old,'seam is outside core')
        new=[]
        for x,y in old:
            v=[move(x),*seams.get((x,y),()),move(y)];new.extend(zip(v,v[1:]))
        target={e for j in range(cut+L)for e in edges(j)}
        check(len(new)==len(target) and set(new)==target,'exact finite edge expansion failed')
        return {'spin':L,'width':W,'minimum_m':max(0,cut-1),'shift_from':cut,'seams':[[x,y,v]for(x,y),v in seams.items()],'thresholds':[th[i]for i in range(W)]}

def endpoints_spec(spec,model):
    high=spec.get('upper');parts=[set(spec.get('missing_in',[])),set(spec.get('missing_out',[]))]
    if high is not None:
        es=high['edges'];slots=([-y for x,y in es if y<0],[-x for x,y in es if x<0])
        for k,v in enumerate(slots):
            check(len(v)==len(set(v)),'duplicate low bridge slot')
            if ('missing_in','missing_out')[k] in spec:check(parts[k]==set(v),'low labels and high bridges disagree')
            parts[k]=set(v)
        source='auto' if high.get('source') is None else None;sink='auto' if high.get('sink') is None else None
    else:
        d=sum(w for _,w,_ in model.orbits)-len(parts[0])+len(parts[1])
        source='auto' if d==1 else None;sink='auto' if d==-1 else None
    source=spec.get('lower_source',source);sink=spec.get('lower_sink',sink)
    for x in (source,sink):check(x is None or x=='auto' or type(x)is int and x>0,'invalid global endpoint')
    return sorted(parts[0]),sorted(parts[1]),source,sink

def layout(model,t,cfg):
    si,so,source,sink=cfg;ho,hi=model.holes(t)
    inc=si+([source]if type(source)is int else[]);out=so+([sink]if type(sink)is int else[])
    check(len(set(inc))==len(inc) and set(inc)<=hi,'named low incoming slot is unavailable')
    check(len(set(out))==len(out) and set(out)<=ho,'named low outgoing slot is unavailable')
    rows=sorted(ho-set(out))+([START]if source=='auto' else[])
    cols=sorted(hi-set(inc))+([FINISH]if sink=='auto' else[])
    check(len(rows)==len(cols),'degree imbalance conflicts with endpoint choices')
    down,up=model.cuts(t,ho,hi)
    entry={**({'source':START if source=='auto' else source}if source is not None else{}),**{f'low{x}':x for x in si},**down}
    exits={**({'sink':FINISH if sink=='auto' else sink}if sink is not None else{}),**{f'low{x}':x for x in so},**up}
    check(len(entry)==len(exits),'winding and endpoint imbalance')
    ri={v:i for i,v in enumerate(rows)};end={v:-1-i for i,v in enumerate(exits.values())}
    def stop(v):
        seen=set()
        while v not in ri and v not in end:
            check(v>0 and v not in seen,'frozen lower cycle or missing slot')
            seen.add(v);v1,j=model.step(v-t,True);check(j>=0,'unaccounted missing low tail');v=t+v1
        return ri[v] if v in ri else end[v]
    return dict(rows=rows,cols=cols,entry=entry,exits=exits,lower=[stop(v)for v in cols],starts=[stop(v)for v in entry.values()])

def high_slots(model,C):
    check(all(C>=z for edge in model.es for z in edge),'a reflected frozen vertex lies outside the upper half-line')
    return tuple({u for e in model.es for u in range(C-e[k]-model.p,-1,-model.p)} for k in (0,1))

def high_neutral(high,model):
    freeout,freein=high_slots(model,high['C'])
    for key in ('source','sink'):
        value=high.get(key)
        check(value is None or type(value)is int and value>=0,'high global endpoint must be a nonnegative offset or null')
    if high.get('source') is not None:check(high['source'] in freein,'global high source collides with frozen bulk')
    if high.get('sink') is not None:check(high['sink'] in freeout,'global high sink collides with frozen bulk')
    seen_out=[x for x,y in high['edges'] if x>=0];seen_in=[y for x,y in high['edges'] if y>=0]
    check(len(seen_out)==len(set(seen_out)) and set(seen_out)==freeout-{high.get('sink')},'incomplete upper outgoing slots')
    check(len(seen_in)==len(set(seen_in)) and set(seen_in)==freein-{high.get('source')},'incomplete upper incoming slots')
    poles=defaultdict(Fraction)
    for a,b in high['edges']:
        check(a!=b and max(a,b)>=0,'invalid high edge')
        if min(a,b)>=0:poles[Fraction(a+b,2)]+=Fraction(1,b-a)
        else:
            u,l,s=(a,-b,1)if b<0 else(b,-a,-1)
            poles[u+l]+=Fraction(s,l);poles[u-l]-=Fraction(s,l)
    check(not any(poles.values()),'high cap fails symbolic rational replay')

def glue(model,t,m,high):
    check(type(m)is int and m>=0,'packet index must be nonnegative')
    n=t+high['C']+model.p*m
    def cv(x):return n-x if x>=0 else -x
    es=[(t+j*model.p+a,t+j*model.p+b)for j in range(m+1)for a,b in model.es]+[(cv(a),cv(b))for a,b in high['edges']]
    check(all(1<=z<=n for e in es for z in e),'finite edge outside interval')
    return n,es

def endpoints(high,n,cfg):
    result=[]
    for key,low,dummy in [('source',cfg[2],START),('sink',cfg[3],FINISH)]:
        if high.get(key)is not None:
            check(low is None,'duplicate global endpoint');result.append(n-high[key])
        else:
            check(low is not None,'global endpoint missing');result.append(dummy if low=='auto' else low)
    return result

def closed_graph(model,t,m,high,cfg,b):
    n,es=glue(model,t,m,high);source,sink=endpoints(high,n,cfg)
    g=succ(es+[(sink,source)]);dom=set(range(1,n+1))
    if START in b['rows']:dom.add(START)
    if FINISH in b['cols']:dom.add(FINISH)
    check(set(g)==dom-set(b['rows']) and set(g.values())==dom-set(b['cols']),'high+bulk slot interface mismatch')
    if not b['rows']:
        seen=set();v=source
        while v not in seen:seen.add(v);v=g[v]
        check(seen==dom and v==source,'frozen cap leaves an isolated cycle')
        return []
    ri={v:i for i,v in enumerate(b['rows'])};seen=set();nxt=[]
    for v in b['cols']:
        while v not in ri:
            check(v not in seen,'frozen paths intersect or cycle');seen.add(v);v=g[v]
        nxt.append(ri[v])
    check(seen==set(g) and len(set(nxt))==len(nxt),'frozen upper+bulk graph contains a closed component')
    return nxt

def audit_lower(model,t,cfg,record):
    si,so,source,sink=cfg;es=[tuple(e)for e in record['edges']];ho,hi=model.holes(t)
    missing_in=set(si)|({record['source']}if source is not None else set())
    missing_out=set(so)|({record['sink']}if sink is not None else set())
    check(len(missing_in)==len(si)+(source is not None) and len(missing_out)==len(so)+(sink is not None),'named and global low ends collide')
    check(source in (None,'auto',record['source']) and sink in (None,'auto',record['sink']),'wrong global endpoint')
    cap=succ(es)
    check(set(cap)==ho-missing_out and set(cap.values())==hi-missing_in and missing_in<=hi and missing_out<=ho,'independent slot check failed')
    check(all(a>0 and b>0 and record['denominator']%(a*a-b*b)==0 for a,b in es) and arc_cost(es)==0,'lower rational total is nonzero')
    down,up=model.cuts(t,ho,hi)
    starts={**({'source':record['source']}if source is not None else {}),**{f'low{x}':x for x in si},**down}
    ends={**({'sink':record['sink']}if sink is not None else {}),**{f'low{x}':x for x in so},**up}
    terminals={v:k for k,v in ends.items()}
    maxcut=max([t]+list(starts.values())+list(ends.values()));vs=[z for e in model.es for z in e]
    span=max(vs)-min(vs);exc=max(max(os)-min(os)+abs(w)*model.p for _,w,os in model.orbits)
    last=max(0,(maxcut+2*(span+exc)-t-min(vs))//model.p+3)
    frozen=[(t+model.p*j+x,t+model.p*j+y)for j in range(last+1)for x,y in model.es]
    g=succ(es+frozen);seen=set();wire={}
    for label,v in starts.items():
        while v not in terminals:
            check(v in g and v not in seen,'finite verification found a cycle or unmatched tail')
            seen.add(v);v=g[v]
        wire[label]=terminals[v]
    check(set(wire.values())==set(ends) and set(cap)<=seen,'lower cut paths do not cover the lower forest')
    return wire

def finite_path(model,t,m,high,cfg,lower):
    n,es=glue(model,t,m,high);g=succ(es+[tuple(e)for e in lower['edges']])
    src=n-high['source'] if high.get('source') is not None else lower['source']
    snk=n-high['sink'] if high.get('sink') is not None else lower['sink'];dom=set(range(1,n+1))
    check(set(g)==dom-{snk} and set(g.values())==dom-{src},'global degrees fail')
    path=[];seen=set();v=src
    while v not in seen:
        seen.add(v);path.append(v)
        if v not in g:break
        v=g[v]
    check(seen==dom and path[-1]==snk and arc_cost(zip(path,path[1:]))==0,'global traversal or rational sum failed')
    return path

def solve(args,model,b,t,cfg,high,m,required):
    rows,cols=b['rows'],b['cols'];el=list(b['entry']);xl=list(b['exits'])
    check(max(rows+cols+[0])<2**63,'matching labels exceed signed 64-bit input')
    check(set(required)<=set(el) and set(required.values())<=set(xl),'unknown required port')
    req=[xl.index(required[k])if k in required else -1 for k in el]
    nxt=closed_graph(model,t,m,high,cfg,b) if high is not None else b['lower']
    head=[len(rows),len(el),int(high is not None),args.limit,args.seed,args.denominators,args.budget]
    text='\n'.join(' '.join(map(str,s)) for s in (head,rows,cols,nxt,b['lower'],b['starts'],req))+'\n'
    run=subprocess.run([str(HERE/'general/matching')],input=text,text=True,capture_output=True,check=True)
    result=[]
    for line in run.stdout.splitlines():
        d,*order=map(int,line.split());check(sorted(order)==list(range(len(rows))),'backend matching is not a bijection')
        es=[(v,cols[j])for v,j in zip(rows,order)]
        rec={'denominator':d,'source':None,'sink':None,'edges':[(a,b)for a,b in es if a>0 and b>0]}
        for i,(key,dummy,glo)in enumerate([('source',START,cfg[2]),('sink',FINISH,cfg[3])]):
            if glo=='auto':rec[key]=next(b if i==0 else a for a,b in es if (a if i==0 else b)==dummy)
            elif glo is not None:rec[key]=glo
        rec['wiring']=audit_lower(model,t,cfg,rec)
        check(all(rec['wiring'][k]==v for k,v in required.items()),'requested wiring missed')
        if high is not None:rec['path']=finite_path(model,t,m,high,cfg,rec)
        result.append(rec)
    return result,run.stderr.strip()

def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--input-index',type=int,default=0);ap.add_argument('--upper',type=Path);ap.add_argument('--lift-limit',type=int,default=100000)
    ap.add_argument('--start',type=int);ap.add_argument('--phases',type=int);ap.add_argument('--m',type=int,nargs='+')
    ap.add_argument('--limit',type=int,default=1);ap.add_argument('--seed',type=int,default=1)
    ap.add_argument('--budget',type=int,default=80000);ap.add_argument('--denominators',type=int,default=65)
    a=ap.parse_args();raw=a.input.read_text()
    try:spec=json.loads(raw)
    except json.JSONDecodeError:spec=[json.loads(line) for line in raw.splitlines() if line.strip()]
    if isinstance(spec,list):spec=spec[a.input_index]
    if 'q' in spec and 'base' in spec and 'prefix' in spec and isinstance(spec.get('period'),list):
        spec={'period':spec['q'],'packet':[[-x,-y]for x,y in spec['period']],
              'upper':{'C':spec['base'],'source':None,'sink':spec['sink'],'edges':spec['prefix']}}
    if a.upper is not None:spec['upper']=json.loads(a.upper.read_text())
    model=Period(spec['period'],spec.get('packet',spec.get('edges')));cfg=endpoints_spec(spec,model)
    high=spec.get('upper')
    lift=model.lift() if model.spin*model.p<=a.lift_limit else {'width':model.spin*model.p,'spin':model.spin,'materialized':False}
    check(high is None or a.m is not None or 'minimum_m' in lift,'supply selected --m values or increase --lift-limit')
    if high is not None:high_neutral(high,model)
    fixed=cfg[0]+cfg[1]+[x for x in cfg[2:] if type(x)is int]
    start=max(1,model.minphase)+(max(fixed) if fixed else 0) if a.start is None else a.start
    count=model.p if a.phases is None else a.phases
    out={'period':model.p,'packet':model.es,'orbits':[{'anchor':r,'winding':w,'tour':v}for r,w,v in model.orbits],
         'lift':lift,'missing_in':cfg[0],'missing_out':cfg[1],'results':[]}
    if high is not None:out['upper']=high
    for t in range(start,start+count):
        b=layout(model,t,cfg)
        if high is not None and a.m is None:
            m0=lift['minimum_m'];check(t+min(lift['thresholds'])>=1,'fresh word spills below one')
            m0=max(m0,(max(lift['thresholds'])-lift['width']-high['C']+model.p-1)//model.p)
            for x,y in high['edges']:
                if min(x,y)<0:
                    u=max(x,y);low=-min(x,y);m0=max(m0,(u+low+1-t-high['C']+model.p-1)//model.p)
            ms=range(m0,m0+model.spin)
        else:ms=(a.m or [None]) if high is not None else [None]
        for m in ms:
            records,status=solve(a,model,b,t,cfg,high,m,spec.get('required_wiring',{}))
            e=dict(t=t,m=m,entry=list(b['entry']),exit=list(b['exits']),records=records,status=status)
            if high is not None:
                n=t+high['C']+model.p*m;e['n']=n
                e['phase_lift_verified']=('minimum_m' in lift and m>=lift['minimum_m'] and
                    t+min(lift['thresholds'])>=1 and t+max(lift['thresholds'])<=n+lift['width'] and
                    all(n-max(x,y)>-min(x,y) for x,y in high['edges'] if min(x,y)<0))
            out['results'].append(e)
            print(f't={t} m={m}: {len(records)} verified; {status}',flush=True)
            a.output.write_text(json.dumps(out,separators=(',',':'))+'\n')

if __name__=='__main__':main()
