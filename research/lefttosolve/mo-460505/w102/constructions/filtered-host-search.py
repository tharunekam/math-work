"""Add hosts only after checking every rooted triangle against mandatory joins and closures."""
import argparse,ctypes as C,json,random,runpy,sys
from itertools import combinations,product
from pathlib import Path
root=Path(__file__).parent

def search(basefile,out,seed,attempts,prior=None):
    env=runpy.run_path(str(root/'bose-hosts.py'),init_globals={'fragment_file':basefile})
    pg,holes,options,idx,bits,names,line,secants,sec,base_ns=(env[k]for k in ('PG','holes','options','idx','bits','names','line','secants','restline','base_ns'))
    frag=json.loads(basefile.read_text());label=lambda v:sum(x*3**i for i,x in enumerate(reversed(v)));neg=lambda v:tuple(-x%3 for x in v)
    orient=[(label(v),label(neg(v)))for v in pg];rng=random.Random(seed)
    lib=C.CDLL('/tmp/check-partial-hulls-enhanced.so');lib.check_partial.argtypes=[C.POINTER(C.c_short),C.POINTER(C.c_int)];w=(C.c_int*4)();lib.check_host_forcing.argtypes=[C.POINTER(C.c_short),C.POINTER(C.c_int),C.POINTER(C.c_int)]
    planes=C.CDLL('/tmp/check-plane-classes.so');planes.possible_vector_hosts.argtypes=[C.POINTER(C.c_short),C.POINTER(C.c_int),C.POINTER(C.c_longlong),C.POINTER(C.c_int)]
    pw=(C.c_int*7)();stats=(C.c_longlong*3)()
    D=(C.c_short*2187)(*([-1]*2187));D[1]=D[2]=0
    for tri in frag['long_orbit_seeds']:
        f=label(tuple(sum(v)%3 for v in zip(*tri)))
        for a in tri:
            for b in tri:
                if a!=b:D[label(tuple((x-y)%3 for x,y in zip(a,b)))]=f
    assert lib.check_partial(D,w)==0 and lib.check_host_forcing(D,w,C.byref(C.c_int()))==0
    assert planes.possible_vector_hosts(D,pw,stats,C.byref(C.c_int()))==0
    selected=[];used=base_ns;native=1<<idx((0,)*6+(1,));forbidden=0;remaining=set(range(36));total=0
    def live(i):return [t for t in options[i]if not (t[0]&(used|native) or t[1]&(used|forbidden)or t[2]&native)]
    def trial(i,t,signs):
        ns,sh,fs,v,a=t;h=holes[i];new=[]
        g1=line(h,a)&~(1<<a);g2=line(a,v)&~(1<<v)
        for gr,value in [(g1,orient[a][signs[0]]),(g2,orient[v][signs[1]]),(sh,0)]:
            for d in names(gr):
                for k in orient[d]:
                    if D[k]==-1:new.append(k);D[k]=value
                    else:assert D[k]==value
        ok=lib.check_partial(D,w)==0 and lib.check_host_forcing(D,w,C.byref(C.c_int()))==0
        if ok:ok=planes.possible_vector_hosts(D,pw,stats,C.byref(C.c_int()))==0
        if not ok:
            for k in new:D[k]=-1
        return ok
    def record(i,t,signs):
        nonlocal used,native,forbidden
        ns,sh,fs,v,a=t
        for p in names(sh&~native):
            for q in names(native):forbidden|=sec(p,q)
        used|=ns;native|=sh;forbidden|=fs
        selected.append({'orbit':i,'vertex_v':pg[v],'vertex_a':pg[a],'signs':signs});remaining.remove(i)
        out.write_text(json.dumps({'base':basefile.name,'seed':seed,'hosts':selected,'total_trials':total,'short_cap_size':native.bit_count(),
            'assigned_directions':sum(x>=0 for x in D)//2,'mandatory_hull_check':'all translation classes of rooted unordered triples pass','forced_vector_hosts':'all support coset constraints pass','plane_class_saturation':'all triple and quadruple intersections, forced-short joins and known host requirements pass'},indent=2)+'\n')
    if prior:
        for h in json.loads(prior.read_text())['hosts']:
            i=h['orbit'];t=next(t for t in live(i) if pg[t[-2]]==tuple(h['vertex_v'])and pg[t[-1]]==tuple(h['vertex_a'])); assert trial(i,t,h['signs']); record(i,t,h['signs'])
    while remaining:
        candidates=[(len(l),rng.random(),i,l)for i in remaining for l in [live(i)] if l];candidates.sort();advanced=False
        for _,_,i,opt in candidates:
            rng.shuffle(opt);opt.sort(key=lambda t:-(t[1]&native).bit_count());count=0
            for t in opt:
                signs=list(product(range(2),repeat=2));rng.shuffle(signs)
                for pair in signs:
                    total+=1;count+=1
                    if trial(i,t,pair):record(i,t,pair);advanced=True;break
                if advanced or count>=attempts:break
            if advanced:break
        if not advanced:break
        print('hosts',len(selected),'last',i,'cap',native.bit_count(),'trials',total,flush=True)
    print('finished',len(selected),'trials',total,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--base',type=Path,default=root/'filtered-bose-base.json');p.add_argument('--out',type=Path,default=root/'filtered-bose-hosts.json');p.add_argument('--seed',type=int,default=460505);p.add_argument('--attempts',type=int,default=20);p.add_argument('--resume',type=Path);a=p.parse_args();search(a.base,a.out,a.seed,a.attempts,a.resume)
