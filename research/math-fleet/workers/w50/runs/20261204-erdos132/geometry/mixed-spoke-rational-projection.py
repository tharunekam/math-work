"""Reduce the universal fifth-phase quadratic, including identically vanishing remainders."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import json,os,subprocess,sys
p=Path(__file__).with_name('circle-host-factor-projection.py');spec=spec_from_file_location('m',p);m=module_from_spec(spec);spec.loader.exec_module(m)
guard_path=Path(__file__).with_name('circle-phase-curve-guards.py');guard_spec=spec_from_file_location('cg',guard_path);cg=module_from_spec(guard_spec);guard_spec.loader.exec_module(cg)
R=m.ctx;zero=R.constant(0);one=R.constant(1)
def eqpoly(terms):
    if not terms:return []
    a,b,d=(min(t[i] for t in terms) for i in range(3))
    coeffs=[{} for _ in range(1+max(t[2]-d for t in terms))]
    for x,y,k,c in terms:coeffs[k-d][x-a,y-b]=int(c)
    return [R.from_dict(v) for v in coeffs]

def rem(f,h):
    v=h.copy();a,b,c=f
    while len(v)>2:
        n=v.pop();v=[t*c for t in v];v[-2]-=a*n;v[-1]-=b*n
    return (v+[zero,zero])[:2]

def evaluate(h,j,k):
    n=len(h)-1
    if n<0:return zero
    z=h[-1];d=one
    for v in h[-2::-1]:
        d*=k;z=z*j+v*d
    return z

def clean(p):
    if not p:return p
    a,b=p.degrees();out=p.to_dict()
    u=min(k[0] for k in out);v=min(k[1] for k in out)
    if u or v:p=R.from_dict({(i-u,j-v):c for (i,j),c in out.items()})
    s=p.content()
    return p//s if s!=1 else p

def solve_sets(eqs,guards):
    if any(not g for g in guards):return set(),[]
    eqs=[clean(v) for v in eqs if v]
    if any(v.is_constant() for v in eqs):return set(),[]
    if not eqs:return set(),[None]
    z=min(eqs,key=len);support=set();curves=[]
    for f,_ in z.factor()[1]:
        if any(not g%f for g in guards):continue
        if not f.degrees()[1]:support.update(m.traces(m.univariate(f)));continue
        tail=[q for q in eqs if q%f]
        if not tail:curves.append(f);continue
        q=min(tail,key=len);out=f.resultant(q,'q');assert out
        support.update(m.traces(m.univariate(out)))
    return support,curves

def solve(row,swap=False):
    if any(not g for g in row['guards']):
        return {'id':row['id'],'word':row['word'],'polys':[]}
    if swap:
        rev=lambda v:[[b,a,r,c] for a,b,r,c in v]
        row={**row,'line':rev(row['line']),'norm':rev(row['norm']),'options':[rev(t) for t in row['options']],'guards':[rev(t) for t in row['guards']]}
    f,n=eqpoly(row['line']),eqpoly(row['norm']);assert len(f)==3 and f[0] and f[2]
    opts=list(map(eqpoly,row['options']));G=list(map(eqpoly,row['guards']))
    plain=[t[0] for t in G if len(t)==1]+[f[0],f[2]]
    n0,n1=rem(f,n);remainders=[rem(f,g) for g in opts];supports=set();wild=[];removed=[]
    def add(eqs,guards,label):
        a,curves=solve_sets(eqs,guards);supports.update(a)
        for curve in curves:
            if curve is None:wild.append([label,['all']]);continue
            witness=cg.curve_guard_witness(curve,f,G,rem)
            if witness is None:wild.append([label,[str(curve)]])
            else:removed.append([label,str(curve),witness])
    def rational(o0,o1,others,branches,which):
        if not o0 or not o1:return
        de=o0.gcd(o1)
        j,k=-(o0//de),o1//de
        guards=plain+[de,j,k]+[clean(evaluate(g,j,k)) for g in G if len(g)!=1]
        if any(not x for x in guards):return
        fixed=[evaluate(f,j,k),*others]
        for no,poly in branches:add([*fixed,poly[0]*k+poly[1]*j],guards,[which,no])
    rational(n0,n1,[],enumerate(remainders),'norm')
    for i,(g0,g1) in enumerate(remainders):
        rational(g0,g1,[n0,n1],[(i,[zero,zero])],'fifth')
        add([n0,n1,g0,g1],plain,['both',i])
    out={'id':row['id'],'word':row['word'],'polys':[[str(v) for v in p] for p in sorted(supports,key=lambda a:(len(a),a))]}
    if wild:out.update(wild=True,curves=wild)
    if removed:out['excludedCurves']=removed
    return out

if __name__=='__main__':
    kind,lo,hi,out=sys.argv[1:5];reverse=len(sys.argv)>5 and sys.argv[5]=='reverse';rows=[]
    ids=range(int(lo),int(hi)) if kind=='one' else json.loads(Path(__file__).with_name('two-fixed-distinct-ids.json').read_text())[int(lo):int(hi)]
    target=Path(out)
    if target.exists() and [v['id'] for v in json.loads(target.read_text())]==list(ids):
        raise SystemExit(0)
    for i in ids:
        raw=json.loads(subprocess.check_output(['node',str(Path(__file__).with_name('mixed-spoke-phase-systems.js')),kind,str(i)]))
        rows.append(solve(raw,reverse))
    temp=target.with_name(target.name+'.tmp.'+str(os.getpid()));temp.write_text(json.dumps(rows,separators=(',',':'))+'\n');os.replace(temp,target)
