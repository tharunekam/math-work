"""Find every second trace at one real algebraic first trace using exact norm projections."""
import json,runpy,sys
from pathlib import Path
from flint import fmpz_poly
P=Path(__file__).parent;T=runpy.run_path(str(P/'trace-intersections.py'));C=T['C']
R=runpy.run_path(str(P.parent/'circle-host-exact-radial-supports.py'))
META=runpy.run_path(str(P/'phase-metadata.py'))['metadata']
def rootboxes(h):
    if list(h) in ([-2,1],[2,1]):
        t=-h[0]*(2**100)
        return [[str(t),str(t)]]
    return R['isolate'](h)
def lift(h):
    z=fmpz_poly([0,1]);one=fmpz_poly([1]);d=len(h)-1
    return sum((int(c)*(z*z+one)**i*z**(d-i) for i,c in enumerate(h)),fmpz_poly([]))
def fixed(m,h,qual=None):
    h=tuple(map(int,h));roots=rootboxes(h);k=[10,6][m]
    if not roots or list(h) in ([-2,1],[2,1],[1,1]):return {'model':m,'h':h,'firstRoots':roots,'excludedFirst':True,'seconds':[]}
    if qual is not None:
        assert qual['model']==m and tuple(map(int,qual['h']))==h
        if qual['retainedRecordGroups']==[]:return {'model':m,'h':list(map(str,h)),'firstRoots':roots,'emptyByPrimes':True,'seconds':[]}
    allowed=None if qual is None or qual['retainedFactorIds'] is None else set(qual['retainedFactorIds'])
    groups=None if qual is None or qual['retainedRecordGroups'] is None else [set(s) for s in qual['retainedRecordGroups']]
    u=lift(h);g=C.from_dict({(0,i):c for i,c in enumerate(u.coeffs()) if c})
    bank,ids=T['polys'](P/('factors-%d.json'%m),True);pool={};wild=set();generic=set()
    for i,f in enumerate(bank):
        if allowed is not None and i not in allowed:continue
        if not f.degrees()[0]:
            if not f%g:
                wild.update(ids[i])
                if len(ids[i])>=k:
                    row=json.loads((P/('generic-%d'%m)/('second-%04d.json'%i)).read_text())
                    assert not row['uncoveredSubsets']
                    generic.update(tuple(map(int,t)) for t in row['support'])
            continue
        for t in T['project'](f,g):pool.setdefault(t,set()).update(ids[i])
    assert len(wild)<k or generic
    out=[]
    for t in sorted(set(pool)|generic,key=lambda v:(len(v),v)):
        s=sorted(pool.get(t,set())|wild)
        if groups is not None:
            needed=[g.intersection(s) for g in groups];s=sorted(set().union(*(v for v in needed if len(v)>=k)))
        if len(s)<k:continue
        if t==(-2,1) or m==0 and t==(2,1):continue
        boxes=rootboxes(t)
        if boxes:out.append({'h':list(map(str,t)),'ids':s,'roots':boxes,**({'powers':META(t)} if qual is None else {})})
    return {'model':m,'h':list(map(str,h)),'firstRoots':roots,**({'firstPowers':META(h)} if qual is None else {}),'genericIds':sorted(wild),'genericSecondSupports':len(generic),'seconds':out}
if __name__=='__main__':
    m=int(sys.argv[1]);h=list(map(int,sys.argv[2].split(',')));r=fixed(m,h);out=Path(sys.argv[3]);out.write_text(json.dumps(r,separators=(',',':'))+'\n');print(m,h,len(r['seconds']),sum(len(x['roots']) for x in r['seconds']))
