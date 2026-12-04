"""Stream root branches to a bounded native CF checker with no large temporary input file."""
from pathlib import Path
from math import prod,isqrt
import subprocess,json,sys,time,tempfile
import fast_residue as f
def run(r,executable,cap=2000000):
    b,c,t,s=r['b'],r['c'],r['t'],r['s'];L=b-1;F={int(p):e for p,e in r['fully_factored']['L'].items()}
    xs=r['seed_xs'] if 'seed_xs' in r else f.known(t,s);high=max(10**120,max(xs));umax=2*b*high+b+1;work=[];square=[];t0=time.monotonic()
    for k in r['squareclasses']:
        if not all(f.local(1%m,b%m,c%m,k%m,m) for m in f.mods):continue
        D=b*k;h=isqrt(D)
        if h*h==D:square.append(k);continue
        num=prod(sum(len(rr) for _,__,rr in f.local_roots(D%(p**(2*e)),p,e)) for p,e in F.items())
        work.append((k,num))
    estimated=sum(n for _,n in work)
    if estimated>cap:return dict(status='stream_budget_skip',t=t,convergent_streams=estimated,budget=cap)
    output=tempfile.TemporaryFile(mode="w+t")
    pr=subprocess.Popen([str(executable)],stdin=subprocess.PIPE,stdout=output,text=True)
    pr.stdin.write(f'{b} {c} {high} {len(work)}\n')
    for k,num in work:
        pr.stdin.write(f'{k} {num}\n');total=0
        for S,M,rs in f.streams(b*k,F):
            g=L//S
            pr.stdin.write(''.join(f'{g} {M} {z}\n' for z in rs));total+=len(rs)
        assert total==num
    pr.stdin.close();assert pr.wait()==0;output.seek(0);lines=output.read().splitlines();output.close();assert len(lines)==len(work)
    rows=[]
    for (key,count),line in zip(work,lines):
        k,ns,nt,np,nv,*vals=map(int,line.split());assert (k,ns)==(key,count) and len(vals)==nv;rows.append([k,ns,nt,np,vals])
    for k in square:
        pts,nt,ns=f.getpts(b*k,L,F,umax);vals=[]
        for U,V in pts:
            if U<=b+1 or (U-b-1)%(2*b) or V%2:continue
            x=(U-b-1)//(2*b);w=c*x+1
            if w%k==0 and isqrt(w//k)**2==w//k:vals.append(x)
        rows.append([k,ns,nt,len(pts),sorted(vals)])
    rows.sort();found=sorted({x for r in rows for x in r[4]});assert set(xs)<=set(found)
    ys=[]
    for x in found:
        a=(x+1)*(b*x+1)*(c*x+1);y=isqrt(a);assert y*y==a;ys.append(str(y))
    return dict(status='complete',index=r['index'],t=t,s=s,abc=[1,b,c],upper_bound=str(high),raw_k_count=r['raw_k_count'],after_projection=len(r['squareclasses']),after_local=len(rows),convergent_streams=estimated,convergent_terms=sum(r[2] for r in rows),pell_solutions=sum(r[3] for r in rows),classes=rows,all_x=found,square_roots=ys,new=sorted(set(found)-set(xs)),seconds=round(time.monotonic()-t0,3))
if __name__=='__main__':
    here=Path(__file__).resolve().parent;rows=json.loads((here/'preflight.json').read_text())
    for ix in map(int,sys.argv[1:]):
        t=next(r['t'] for r in rows if r['index']==ix);p=json.loads((here/f'projection-{t}.json').read_text());out=run(p,here/'stream_cf')
        (here/f'native-{t}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
        print(ix,t,out['status'],'streams',out['convergent_streams'],'terms',out.get('convergent_terms'),'Pell',out.get('pell_solutions'),'new',out.get('new'),'seconds',out.get('seconds'),flush=True)
