from fractions import Fraction as F
from pathlib import Path
import hashlib,json,sys
from analyze import DIR,Z,add,neg,mul,sub,sign,dif
def frac(p):return tuple(F(x) for x in p)
def divide(x,y):
    a,b=y
    return mul(x,((a+b)/(a*a+a*b-b*b),-b/(a*a+a*b-b*b)))
def normalized(v):
    t=next(x for x in v if x!=Z)
    return tuple(divide(x,t) for x in v)
def jsonpair(v):return [str(x) for x in v]
def dot(row,v):
    return add(add(mul(row[0],v[0]),mul(row[1],v[1])),mul(row[2],v[2]))
def rotate(mat,v):return tuple(dot(row,v) for row in mat)
def catalog():
    source=DIR.parent/'source-review'
    names={r['name'] for r in json.loads((source/'2011-named-directions.json').read_text())['orbits']}
    bundle=json.loads((source/'golden-icosahedral-symmetry.json').read_text())
    matrices=[[[frac(c) for c in row] for row in mat] for mat in bundle['symmetry']['matrices']]
    table={}
    for family in bundle['orbits']:
        if family['name'] not in names:continue
        proto=tuple(map(frac,family['prototype']));unit=frac(family['unitLength'])
        for i,mat in enumerate(matrices):
            v=rotate(mat,proto)
            key=normalized(v)
            table.setdefault(key,(family['name'],i,v,unit))
    return table
def classify(d,table):
    d=tuple(map(frac,d));row=table.get(normalized(d))
    if row is None: return None
    name,rotation,v,unit=row
    j=next(i for i in range(3) if v[i]!=Z)
    factor=divide(d[j],mul(unit,v[j]))
    assert tuple(mul(mul(t,unit),factor) for t in v)==d
    s=sign(factor);factor=factor if s==1 else neg(factor)
    return name,rotation,s,factor
def metadata(n):
    path=DIR/(n+'.json');doc=json.loads(path.read_text());table=catalog()
    pts=[v['point'] for v in doc['vertices']];out=[]
    for (u,v) in doc['edges']:
        name,rotation,sense,factor=classify(dif(pts[v],pts[u]),table)
        out.append(dict(u=u,v=v,family=name,rotation=rotation,sense=sense,factor=jsonpair(factor)))
    mats=DIR.parent/'source-review'/'golden-icosahedral-symmetry.json'
    j=dict(geometry_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),catalog_sha256=hashlib.sha256(mats.read_bytes()).hexdigest(),
           basis=['1','phi'],relation='p[v]-p[u] = sense * factor * unitLength * matrix[rotation] * prototype',edges=out)
    (DIR/(n+'-struts.json')).write_text(json.dumps(j,indent=1)+'\n')
if __name__=='__main__':metadata(sys.argv[1] if len(sys.argv)>1 else 'witness-centerline')
