"""Native integer shared-pole model; exact verification is solver-independent."""
from bridge_residues import *
sys.path.insert(0,'/tmp/oma-w09-cpsat')
from ortools.sat.python import cp_model

def solve(C,K,seconds,seed,short,workers,default_hint,free_ends,odd_high,fixed=(),high_source=True,high_sink=True,max_holes=None):
    start=time.monotonic();model=cp_model.CpModel();base_needs=full_slots(C);roof=max(x for x,d in base_needs)
    needs=base_needs-set(slots_of(fixed));fixed_set=set(fixed)
    assert len(slots_of(fixed))==len(set(slots_of(fixed))) and set(slots_of(fixed))<=base_needs
    used_low={(a,1) for a,b in fixed if a<0}|{(b,0) for a,b in fixed if b<0}
    slot=defaultdict(list);edges={};coef=defaultdict(list);lowuse=defaultdict(list);pair=defaultdict(list)
    table=caps_by_source(C);fw=defaultdict(list);rv=defaultdict(list);endpts={};baseline=set()
    def variable(es):
        v=model.new_bool_var('');edges[es]=v
        a,b=es
        if a>=0:slot[a,0].append(v)
        if b>=0:slot[b,1].append(v)
        pair[min(a,b),max(a,b)].append(v)
        return v
    for u,dr in sorted(needs):
        if dr:continue
        olda,oldb=table[u%8];original=u+olda-oldb
        for v in (range(roof+1) if odd_high else range(u%2,roof+1,2)):
            if v==u or (v,1) not in needs or (v,u) in fixed_set:continue
            if short is not None and abs(v-u)>short and v!=original:continue
            x=variable((u,v));coef[u+v].append((x,Fraction(2,v-u)))
            if v==original:baseline.add(x.index)
    for l in range(1,K+1):
        for u,d in sorted(needs):
            edge=(u,-l)if d==0 else (-l,u)
            if (-l,d) in used_low or edge[::-1] in fixed_set:continue
            x=variable(edge)
            q=Fraction(2 if d==0 else -2,l);coef[2*(u+l)].append((x,q));coef[2*(u-l)].append((x,-q))
            lowuse[l,d].append(x);(fw if d==0 else rv)[u%2].append(x)
    locked=defaultdict(Fraction)
    for a,b in fixed:
        if min(a,b)>=0:locked[a+b]+=Fraction(2,b-a)
        else:
            u,l,z=(a,-b,1) if b<0 else (b,-a,-1)
            locked[2*(u+l)]+=Fraction(2*z,l);locked[2*(u-l)]-=Fraction(2*z,l)
    if any(locked.values()):
        one=model.new_constant(1)
        for c,v in locked.items():
            if v:coef[c].append((one,v))
    for idx,choices in lowuse.items():model.add_at_most_one(choices)
    for ch in pair.values():
        if len(ch)>1:model.add_at_most_one(ch)
    for d in (0,1):
        vs={}
        if not (high_source if d else high_sink):endpts[d]=vs;continue
        for u,z in sorted(needs):
            if d==z and (free_ends or u%2==((1-d)^(C%2))):
                x=model.new_bool_var('');vs[u]=x;slot[u,d].append(x)
        if max_holes is None:model.add_exactly_one(vs.values())
        endpts[d]=vs
    if max_holes is None:
        for u in endpts[0].keys()&endpts[1].keys():model.add_at_most_one(endpts[0][u],endpts[1][u])
    else:model.add(sum(endpts[0].values())+sum(endpts[1].values())<=max_holes)
    for s0 in sorted(needs):model.add_exactly_one(slot[s0])
    if not free_ends and not odd_high and high_source and high_sink:
        for par,delta in [(C%2,-2),(1-C%2,3)]:model.add(sum(fw[par])-sum(rv[par])==delta)
    if free_ends or odd_high:
        raw=sum(1 if d==0 else -1 for u,d in base_needs if u%2==0)
        fixed_bridge=sum(1 for a,b in fixed if b<0 and a%2==0)-sum(1 for a,b in fixed if a<0 and b%2==0)
        k=model.new_int_var(-roof,roof,'')
        eq=sum(fw[0])-sum(rv[0])+sum(v for u,v in endpts[0].items()if not u%2)-sum(v for u,v in endpts[1].items()if not u%2)
        model.add(eq+fixed_bridge-raw==4*k)
    forced=set()
    for c,terms in coef.items():
        M=math.lcm(*(q.denominator for x,q in terms));weights=[int(q*M)for x,q in terms]
        xs=[x for x,q in terms];abs_sum=sum(map(abs,weights))
        if abs_sum < 2**60:model.add(cp_model.LinearExpr.weighted_sum(xs,weights)==0)
        for m in moduli(dict(enumerate(map(abs,weights))),M):
            vals=[((w+m//2)%m)-m//2 for w in weights];p=[(x,w) for x,w in zip(xs,vals) if w]
            if not p:continue
            low=sum(min(w,0)for x,w in p);high=sum(max(w,0)for x,w in p)
            lc=-(abs(low)//m) if low<=0 else (low+m-1)//m;hc=high//m
            if lc==hc==0 and all(w>0 for x,w in p):forced.update(x.index for x,w in p)
            var=model.new_int_var(lc,hc,'')
            model.add(cp_model.LinearExpr.weighted_sum([x for x,w in p],[w for x,w in p])==m*var)
            # Exact per-modulus local propagation, ignoring cross-group dependencies.
            if m<=64:
                n=len(p);ff=[1];mask=(1<<m)-1
                def rot(b,w):
                    w%=m
                    return ((b<<w)|(b>>(m-w)))&mask
                for x,w in p:ff.append(ff[-1]|rot(ff[-1],w))
                avail=1
                for j in range(n-1,-1,-1):
                    x,w=p[j]
                    if not (rot(ff[j],w)&avail):forced.add(x.index)
                    avail|=rot(avail,-w)
    for v in edges.values():
        if v.index in forced:model.add(v==0)
        elif default_hint:model.add_hint(v,int(v.index in baseline))
    checked=model.validate()
    if checked:raise RuntimeError(checked)
    rec=dict(C=C,K=K,max_short_edge=short,workers=workers,seed=seed,bridge_counts='free',overlap=True,free_endpoints=free_ends,odd_high=odd_high,
             fixed_arcs=len(fixed),high_source=high_source,high_sink=high_sink,variables=len(model.proto.variables),constraints=len(model.proto.constraints),forced_arc_zeros=len(forced))
    cycles_cut=0
    while True:
        remaining=seconds-(time.monotonic()-start)
        if remaining<.1:status='UNKNOWN';break
        engine=cp_model.CpSolver();engine.parameters.max_time_in_seconds=remaining
        engine.parameters.num_workers=workers;engine.parameters.random_seed=seed
        engine.parameters.stop_after_first_solution=True
        status=engine.status_name(engine.solve(model))
        if status not in ('OPTIMAL','FEASIBLE'):break
        es=list(fixed)+[e for e,v in edges.items() if engine.value(v)]
        if max_holes is not None:
            unfilled=sorted(base_needs-set(slots_of(es)))
            if any(sum(k==d for _,k in unfilled)>1 for d in (0,1)) or (len(unfilled)==2 and unfilled[0][0]==unfilled[1][0]):
                return {**rec,'status':'PARTIAL','edges':es,'missing':unfilled,'seconds':round(time.monotonic()-start,3)}
        source=next((u for u,v in endpts[1].items() if engine.value(v)),None);sink=next((u for u,v in endpts[0].items() if engine.value(v)),None)
        info=verify(C,es,source,sink,True,True,free_ends,odd_high);nxt=dict(frozen(C,roof+48)+es);unseen=set(nxt);cycs=[]
        while unseen:
            u=next(iter(unseen));vtx=[];seen={}
            while u in unseen:
                unseen.remove(u);seen[u]=len(vtx);vtx.append(u);u=nxt[u]
            if u in seen:cycs.append(vtx[seen[u]:])
        if cycs and not cycles_cut:
            first=HERE/f'bridge-cp-first-cover-{C}-{K}-{seed}.json'
            first.write_text(json.dumps(dict(C=C,source=source,sink=sink,edges=es,cycles=cycs,**info),indent=2)+'\n')
            print(f'raw cover saved {first}',flush=True)
        if cycs:
            for cy in cycs:model.add_bool_or([edges[u,nxt[u]].Not() for u in cy if (u,nxt[u]) in edges])
            cycles_cut+=len(cycs);continue
        ports=strand_map(C,es,source,sink)
        path=HERE/f'bridge-cp-candidate-{C}-{K}-{seed}.json'
        path.write_text(json.dumps(dict(C=C,source=source,sink=sink,edges=es,ports=ports,**info),indent=2)+'\n')
        rec['witness']=str(path);status='SAT';break
    return {**rec,'status':status,'cycles_cut':cycles_cut,'seconds':round(time.monotonic()-start,3)}

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('Cs',type=int,nargs='+');p.add_argument('--K',type=int,default=10);p.add_argument('--seconds',type=int,default=15);p.add_argument('--seed',type=int,default=1);p.add_argument('--workers',type=int,default=2);p.add_argument('--short',type=int);p.add_argument('--hint',action='store_true');p.add_argument('--free-ends',action='store_true');p.add_argument('--odd-high',action='store_true');p.add_argument('--log',required=True);a=p.parse_args()
 for C in a.Cs:
    rec=solve(C,a.K,a.seconds,a.seed,a.short,a.workers,a.hint,a.free_ends,a.odd_high);ln=json.dumps(rec);print(ln,flush=True)
    with open(a.log,'a')as f:print(ln,file=f)
    if rec['status']=='SAT':break
