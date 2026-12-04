"""Shared midpoint residues of independent high edges and long high/low bridges."""
from bridge_cap import *
from itertools import combinations
from search import Formula, moduli, simplify, encode_residue, CADICAL

def exactly_k(f,vs,k):
    for group in combinations(vs,k+1):f.clauses.append([-x for x in group])
    for group in combinations(vs,len(vs)-k+1):f.clauses.append(list(group))

def count_exact(f,vs,k):
    """Unary state chain for an exact count of arbitrary signed literals."""
    n=len(vs)
    if not 0<=k<=n:
        f.clauses.append([]);return
    layers=[{j:f.fresh() for j in range(max(0,k-(n-i)),min(k,i)+1)} for i in range(n+1)]
    f.clauses.append([layers[0][0]])
    for i,x in enumerate(vs):
        for j,v in layers[i].items():
            for b in (0,1):
                dest=layers[i+1].get(j+b)
                f.clauses.append([-v,(-x if b else x)]+([] if dest is None else [dest]))

def disjunction(f,vs):
    if len(vs)==1:return vs[0]
    v=f.fresh();f.clauses.extend([[-u,v] for u in vs]);f.clauses.append([-v,*vs]);return v

def build(C,K,all_labels=False,overlap=False,free_counts=False,short=None):
    f=Formula();need=full_slots(C);roof=max(x for x,d in need)
    items={};by_slot=defaultdict(list);groups=defaultdict(list);table=caps_by_source(C)
    for center in range(1,roof):
        for d in range(1,min(center,roof-center)+1):
            terms={}
            for sign in (1,-1):
                a,b=center-sign*d,center+sign*d
                if (a,0) not in need or (b,1) not in need:continue
                if short is not None and abs(a-b)>short:
                    old_x,old_y=table[a%8]
                    if b!=a+old_x-old_y:continue
                v=f.fresh();items[v]=('edge',(a,b));terms[sign]=v
                by_slot[a,0].append(v);by_slot[b,1].append(v)
            if len(terms)==2:f.clauses.append([-terms[1],-terms[-1]])
            if terms:groups[center].append((d,1,terms))
    polar=defaultdict(lambda:defaultdict(list));activity=defaultdict(list)
    for k in range(1,K+1):
        low=k if all_labels else 2*k
        w=Fraction(2,low);pairvars=defaultdict(list);label_activity=[]
        for fw in (True,False):
            direction_activity=[]
            for par in ((0,1) if free_counts else (int(fw)^(C%2),)):
                on=f.fresh();direction_activity.append(on);label_activity.append(on)
                activity[fw,par].append(on)
                candidates=[]
                for u,d in sorted(need):
                    if d!=int(not fw) or u%2!=par:continue
                    v=f.fresh();candidates.append(v);by_slot[u,d].append(v);pairvars[u].append(v)
                    items[v]=('edge',(u,-low) if fw else (-low,u))
                    sign=1 if fw else -1
                    # Different u may contribute equal signs to the same center.
                    # Keep the two high vertices independent, while reciprocal
                    # arcs on one high/low vertex pair are excluded below.
                    polar[u+low,w.denominator,w.numerator,u][sign].append(v)
                    polar[u-low,w.denominator,w.numerator,u][-sign].append(v)
                f.exactly_one([*candidates,-on])
            if len(direction_activity)==2:f.clauses.append([-x for x in direction_activity])
        if not overlap:
            for x,y in combinations(label_activity,2):f.clauses.append([-x,-y])
        for pair in pairvars.values():
            if len(pair)==2:f.clauses.append([-v for v in pair])
    if free_counts:
        for par,delta in ((C%2,-2),(1-C%2,3)):
            fw=activity[True,par];rv=activity[False,par]
            count_exact(f,fw+[-v for v in rv],len(rv)+delta)
    else:
        exactly_k(f,activity[True,1-C%2],3);exactly_k(f,activity[False,C%2],2)
    for (c,den,num,u),signs in polar.items():
        terms={sg:disjunction(f,vs) for sg,vs in signs.items()}
        groups[c].append((den,num,terms))
    for kind,par in ((0,1-C%2),(1,C%2)):
        options=[]
        for u,d in sorted(need):
            if d==kind and u%2==par:
                v=f.fresh();items[v]=('sink' if kind==0 else 'source',u)
                options.append(v);by_slot[u,d].append(v)
        f.exactly_one(options)
    for p in sorted(need):f.exactly_one(by_slot[p])
    for terms in groups.values():
        M=math.lcm(*(d for d,_,vs in terms))
        co={i:(M//d)*num for i,(d,num,vs) in enumerate(terms)}
        options={i:set(vs)|{0} for i,(_,_,vs) in enumerate(terms)}
        edgevars={(i,s):v for i,(_,_,ss) in enumerate(terms) for s,v in ss.items()}
        ms=moduli(co,M);simplify(options,ms,co)
        for (i,s),v in edgevars.items():
            if s not in options[i]:f.clauses.append([-v])
        for mod in ms:encode_residue(f,options,edgevars,co,mod)
    return f,items,roof

def verify(C,edges,source,sink,overlap=False,free_counts=False,free_ends=False,odd_high=False):
    assert free_ends or (source%2==C%2 and sink%2!=C%2)
    assert source is None or sink is None or source!=sink
    have=slots_of(edges);need=full_slots(C)-{(source,1),(sink,0)}
    assert len(have)==len(need) and set(have)==need
    fw=[-b for a,b in edges if b<0];rv=[-a for a,b in edges if a<0]
    assert len(fw)==len(set(fw)) and len(rv)==len(set(rv))
    assert len(fw)==len(rv)+1+int(source is not None)-int(sink is not None) and (free_counts or (len(fw),len(rv))==(3,2))
    assert overlap or len(set(fw+rv))==len(fw)+len(rv)
    assert not any((b,a) in set(edges) for a,b in edges)
    assert all(x>0 for x in fw+rv)
    polar=defaultdict(Fraction)
    for a,b in edges:
        if min(a,b)>=0:
            assert a!=b and (odd_high or (a-b)%2==0)
            polar[Fraction(a+b,2)]+=Fraction(1,2*(b-a))
        elif a<0:
            assert free_counts or b%2==C%2
            polar[b-a]-=Fraction(1,-2*a);polar[b+a]+=Fraction(1,-2*a)
        else:
            assert free_counts or a%2!=C%2
            polar[a-b]+=Fraction(1,-2*b);polar[a+b]-=Fraction(1,-2*b)
    assert not any(polar.values())
    return dict(low_in=fw,low_out=rv,nonzero_residues=0)

def go(C,K,seconds,seed,all_labels=False,overlap=False,free_counts=False,short=None):
    start=time.monotonic(); f,items,roof=build(C,K,all_labels,overlap,free_counts,short);status='UNKNOWN';hits=0
    with tempfile.TemporaryDirectory() as d:
        path=Path(d)/'model.cnf'
        while True:
            rem=seconds-(time.monotonic()-start)
            if rem<0:break
            f.save(path)
            try:r=subprocess.run([CADICAL,'-q',f'--seed={seed}',str(path)],text=True,capture_output=True,timeout=rem)
            except subprocess.TimeoutExpired:break
            if r.returncode==20:status='UNSAT';break
            if r.returncode!=10:raise RuntimeError(r.stderr)
            active={int(i) for l in r.stdout.splitlines() if l.startswith('v ') for i in l[2:].split() if int(i)>0}
            ass=[(v,*x) for v,x in items.items() if v in active];hits+=1
            source=next(x for v,t,x in ass if t=='source');sink=next(x for v,t,x in ass if t=='sink')
            es=[x for v,t,x in ass if t=='edge'];arcs={x:v for v,t,x in ass if t=='edge'}
            info=verify(C,es,source,sink,overlap,free_counts);nxt=dict(frozen(C,roof+48)+es);unseen=set(nxt);cycles=[]
            while unseen:
                x=next(iter(unseen));local=[];at={}
                while x in unseen:
                    unseen.remove(x);at[x]=len(local);local.append(x);x=nxt[x]
                if x in at:cycles.append(local[at[x]:])
            if cycles:
                for cy in cycles:f.clauses.append(list({-arcs[x,nxt[x]]for x in cy if (x,nxt[x]) in arcs}))
                continue
            ports=strand_map(C,es,source,sink)
            witness=HERE/f'bridge-shared-candidate-{C}-{K}-{seed}-all{int(all_labels)}-overlap{int(overlap)}-free{int(free_counts)}.json'
            witness.write_text(json.dumps(dict(C=C,source=source,sink=sink,edges=es,ports=ports,**info),indent=2)+'\n')
            status='SAT';break
    rec=dict(C=C,optional_short_jump=short,free_counts=free_counts,overlap=overlap,label_domain=list(range(1,K+1)) if all_labels else list(range(2,2*K+1,2)),seed=seed,status=status,raw_models=hits,vars=f.n,clauses=len(f.clauses),seconds=round(time.monotonic()-start,3))
    if status=='SAT':rec['witness']=str(witness)
    return rec

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('Cs',nargs='+',type=int);p.add_argument('--short',type=int);p.add_argument('--free-counts',action='store_true');p.add_argument('--overlap',action='store_true');p.add_argument('--all-labels',action='store_true');p.add_argument('--K',type=int,default=7);p.add_argument('--seconds',type=int,default=10);p.add_argument('--seed',type=int,default=1);p.add_argument('--log',required=True);a=p.parse_args()
 for C in a.Cs:
    res=go(C,a.K,a.seconds,a.seed,a.all_labels,a.overlap,a.free_counts,a.short);line=json.dumps(res);print(line,flush=True)
    with open(a.log,'a')as f:print(line,file=f)
    if res['status']=='SAT':break
