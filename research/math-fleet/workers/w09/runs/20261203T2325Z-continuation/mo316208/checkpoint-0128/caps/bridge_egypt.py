"""Variable long-bridge rows with independent one- or two-edge pole compensations."""
from bridge_cap import *
from bridge_residues import verify
from itertools import product

def patterns(roof,lowmax):
    vals=defaultdict(list);q=Fraction
    for a in range(1,roof//2+1):
        vals[q(1,a)].append((a,))
        for b in range(a+1,roof//2+1):
            for sa in (-1,1):
                for sb in (-1,1):
                    v=q(sa,a)+q(sb,b)
                    if v>0:vals[v].append((sa*a,sb*b))
    return {l:vals[q(2,l)]for l in range(1,lowmax+1)}

def go(C,lowmax,radius,arity,seconds,seed):
    start=time.monotonic();need=full_slots(C);roof=max(v for v,k in need);col={s:i+1 for i,s in enumerate(sorted(need))}
    frozenlimit=roof+48;lowbase=frozenlimit+2;hub=lowbase+lowmax+1
    src_col,sink_col,fro_col=range(len(need)+lowmax+1,len(need)+lowmax+4)
    all_rows=[]
    def add(es,extra=()):
        t=slots_of(es)
        if len(set(t))<len(t) or any(s not in need for s in t):return
        def enc(x):return x if x>=0 else lowbase-x
        all_rows.append(([col[s]for s in t]+list(extra),[(enc(a),enc(b))for a,b in es]))
    for shape in tile_library(radius,arity):
        r=max(map(abs,shape))
        for c in range(r,roof-r+1):
            for sign in (-1,1):add([(c+sign*x,c-sign*x)for x in shape])
    neutral=len(all_rows);lib=patterns(roof,lowmax)
    for low in range(1,lowmax+1):
        lcol=len(need)+low
        all_rows.append(([lcol],[]))
        for (u,kind) in need:
            fw=kind==0
            if u%2!=int(fw):continue
            sign=1 if fw else -1
            branch=(u,-low) if fw else (-low,u)
            sides=[]
            for c,weight in [(u-low,sign),(u+low,-sign)]:
                choices=[]
                for shape in lib[low]:
                    es=[(c-weight*d,c+weight*d)for d in shape]
                    if all((a,0) in need and (b,1) in need for a,b in es):choices.append(es)
                sides.append(choices)
            for l,r in product(*sides):add([branch,*l,*r],[lcol])
    for (u,d) in need:
        if u%2!=1-d:continue
        all_rows.append(([src_col if d else sink_col,col[u,d]],[(hub,u)if d else (u,hub)]))
    immut=set(frozen(C,frozenlimit));all_rows.append(([fro_col],list(immut)))
    random.Random(seed).shuffle(all_rows);ls=[f'{hub+1} {fro_col} {seconds} {len(all_rows)}']
    for cs,es in all_rows:ls.append(' '.join(map(str,[len(cs),len(es),*cs,*(v for e in es for v in e)])))
    z=subprocess.run([str(HERE/'cap-dlx')],input='\n'.join(ls)+'\n',text=True,capture_output=True,check=True).stdout.splitlines()
    status,n=z[0].split();row=dict(C=C,lowmax=lowmax,radius=radius,arity=arity,rows=len(all_rows),neutral_rows=neutral,seed=seed,status=status,nodes=int(n),seconds=round(time.monotonic()-start,3))
    if status=='SAT':
        aa=[tuple(map(int,l.split())) for l in z[1:]]
        src=next(b for a,b in aa if a==hub);snk=next(a for a,b in aa if b==hub)
        def de(x):return x if x<lowbase else lowbase-x
        es=[(de(a),de(b)) for a,b in aa if (a,b) not in immut and hub not in (a,b)]
        checks=verify(C,es,src,snk);ports=strand_map(C,es,src,snk)
        path=HERE/f'bridge-split-candidate-{C}-{lowmax}-{seed}.json'
        path.write_text(json.dumps(dict(C=C,source=src,sink=snk,edges=es,ports=ports,**checks),indent=2)+'\n');row['witness']=str(path)
    return row

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('Cs',nargs='+',type=int);p.add_argument('--radius',type=int,default=24);p.add_argument('--arity',type=int,default=4);p.add_argument('--seed',type=int,default=1);p.add_argument('--lowmax',type=int,default=12);p.add_argument('--seconds',type=int,default=8);p.add_argument('--log',required=True);a=p.parse_args()
 for C in a.Cs:
    r=go(C,a.lowmax,a.radius,a.arity,a.seconds,a.seed);s=json.dumps(r);print(s,flush=True)
    with open(a.log,'a')as f:print(s,file=f)
    if r['status']=='SAT':break
