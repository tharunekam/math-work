"""Subdivide unsolved simplices at an edge and independently replay every accepted cell."""
import errno,json,sys,time
from pathlib import Path
from adaptive import mixture
from compact import P,simplex,convert,verify
def descend(vs,depth,seed,budget,maxdepth):
    r=mixture(vs,budget=budget,seed=seed,wide=True)
    if 'policies' in r:return convert(vs,r,True)
    if depth>=maxdepth:return r
    i,j=r['edge'];mid=tuple((x+y)//2 for x,y in zip(vs[i],vs[j]))
    assert all(2*m==x+y for m,x,y in zip(mid,vs[i],vs[j]))
    a,b=vs.copy(),vs.copy();a[j]=mid;b[i]=mid
    return {'edge':[i,j],'children':[descend(a,depth+1,seed+8681,budget,maxdepth),
                                    descend(b,depth+1,seed+1879,budget,maxdepth)]}
def run(start,stop,budget,depth):
    out=P/f'adaptive-{start}-{stop}.json'
    completed=json.loads(out.read_text()) if out.exists() else {}
    short={}
    for f in P.glob('mixed-*.json'):
        short.update(json.loads(f.read_text()))
    for sid in range(start,stop):
        if short.get(str(sid)) or str(sid) in completed:continue
        r=descend(simplex(sid),0,811*sid+13,budget,depth)
        got=verify(sid,r)
        completed[str(sid)]=r
        if sid%10==0:print(sid,got,flush=True)
        while True:
            try:
                tmp=out.with_suffix('.tmp')
                tmp.write_text(json.dumps(completed,separators=(',',':'))+'\n')
                tmp.replace(out);break
            except OSError as e:
                if e.errno!=errno.ENOSPC:raise
                if sid+1!=stop:break
                time.sleep(5)
    print('done',len(completed),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
