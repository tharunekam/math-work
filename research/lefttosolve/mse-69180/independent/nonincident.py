"""Independent exact verifier for the compatible Perkel model. No numerical decision tests."""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
MODEL = ROOT / 'reconstruct/witness-compatible.json'
STRUTS = ROOT / 'reconstruct/witness-compatible-struts.json'
HIST = ROOT / 'source-original.vZome'
NAMED = ROOT / 'source-review/2011-named-directions.json'
SYM = ROOT / 'source-review/golden-icosahedral-symmetry.json'
MESH = ROOT / 'source-review/solid-connectors-shapes.json'
ZERO = (0, 0)
ONE = (1, 0)
PHI = (0, 1)

def add(x,y): return (x[0]+y[0], x[1]+y[1])
def sub(x,y): return (x[0]-y[0], x[1]-y[1])
def mul(x,y):
    a,b=x
    c,d=y
    return (a*c+b*d, a*d+b*c+b*d)
def neg(x): return (-x[0],-x[1])
def sign(x):
    # 2(a+b*phi) = (2a+b) + b*sqrt(5). Compare squares only for opposed signs.
    a,b=x
    c=2*a+b
    if b==0: return (c>0)-(c<0)
    if c==0 or (c>0)==(b>0): return 1 if b>0 else -1
    delta=c*c-5*b*b
    assert delta!=0
    return (1 if c>0 else -1) * (1 if delta>0 else -1)
def dot(v,w):
    t=ZERO
    for x,y in zip(v,w): t=add(t,mul(x,y))
    return t
def minus(v,w): return tuple(sub(x,y) for x,y in zip(v,w))
def times(k,v): return tuple(mul(k,x) for x in v)
def scalar(x): return tuple(Fraction(i) for i in x)
def transform(mat,v): return tuple(dot(tuple(map(scalar,row)),v) for row in mat)
def pack_ratio(r):
    n,d=r
    x,y=d
    conj=(x+y,-y)
    norm=x*x+x*y-y*y
    return [str(Fraction(z,norm)) for z in mul(n,conj)]
def ratio_less(r,s):
    return sign(sub(mul(r[0],s[1]),mul(s[0],r[1])))<0
def small(rs):
    best=rs[0]
    for cand in rs[1:]:
        if ratio_less(cand,best): best=cand
    return best
def digest(p): return sha256(p.read_bytes()).hexdigest()

def point_segment(p,a,b):
    u=minus(b,a); w=minus(p,a)
    A=dot(u,u);T=dot(u,w);W=dot(w,w)
    assert sign(A)>0
    if sign(T)<=0: return (W,ONE)
    if sign(sub(T,A))>=0:
        v=minus(p,b);return (dot(v,v),ONE)
    return (sub(mul(A,W),mul(T,T)),A)

def interior_segment_distance(p,q,r,s):
    u,v,w=minus(q,p),minus(s,r),minus(p,r)
    a,b,c,d,e=dot(u,u),dot(u,v),dot(v,v),dot(u,w),dot(v,w)
    det=sub(mul(a,c),mul(b,b))
    assert sign(det)>=0
    if sign(det)==0: return None
    sn=sub(mul(b,e),mul(c,d));tn=sub(mul(a,e),mul(b,d))
    if any(sign(z)<0 for z in [sn,tn,sub(det,sn),sub(det,tn)]): return None
    return (sub(add(mul(dot(w,w),det),mul(d,sn)),mul(e,tn)),det)

def inspect_model():
    model=json.loads(MODEL.read_bytes())
    props=json.loads(STRUTS.read_bytes())
    historical=json.loads(NAMED.read_bytes())
    symmetry=json.loads(SYM.read_bytes())
    assert model['scalar_basis']==['1','phi'] and model['scale']==1
    assert props['geometry_sha256']==digest(MODEL) and props['catalog_sha256']==digest(SYM)
    ids=[v['id'] for v in model['vertices']]
    assert ids==list(range(57))
    pts=[tuple(tuple(z) for z in v['point']) for v in model['vertices']]
    assert len(set(pts))==57
    labels=[tuple(v['brouwer']) for v in model['vertices']]
    assert set(labels)==set(product(range(3),range(19)))
    E=[tuple(e) for e in model['edges']]
    actual={tuple(sorted(e)) for e in E}
    assert len(E)==len(actual)==171
    ref=set()
    for i,(a,b) in enumerate(labels):
        for j,(c,d) in enumerate(labels):
            if (a+1)%3==c and pow(d-b,3,19)==pow(2,6*a,19):
                ref.add(tuple(sorted((i,j))))
    assert ref==actual
    catalog={o['name']:o for o in historical['orbits']}
    native={o['name']:o for o in symmetry['orbits']}
    matrices=symmetry['symmetry']['matrices']
    assert len(matrices)==60 and len(catalog)==19
    original=ET.parse(HIST)
    chosen={node.get('name') for node in original.iter() if node.tag.rsplit('}',1)[-1]=='Direction' and node.get('name')}
    assert chosen-set(catalog)=={'0','1','2','6'} and set(catalog)<=chosen
    chosen=set(catalog)
    seen=set(); families=Counter(); lengths=Counter()
    factors={}
    f=ONE
    for power in range(0,30):
        for m in (1,2):factors[mul(f,(m,0))]=(m,power)
        f=mul(f,PHI)
    rows=props['edges']
    assert len(rows)==171
    for row in rows:
        i,j=row['u'],row['v'];key=tuple(sorted((i,j)))
        assert key in actual and key not in seen
        seen.add(key)
        fam=row['family'];rotation=row['rotation'];sense=row['sense']
        factor=scalar(row['factor'])
        assert fam in chosen and sense in (-1,1) and 0<=rotation<60 and factor in factors
        o=catalog[fam]
        assert o['prototype']==native[fam]['prototype'] and o['unitLength']==native[fam]['unitLength']
        proto=tuple(map(scalar,o['prototype']))
        ray=transform(matrices[rotation],proto)
        vec=times(mul((sense,0),mul(factor,scalar(o['unitLength']))),ray)
        assert vec==minus(pts[j],pts[i]),(row,vec,minus(pts[j],pts[i]))
        families[fam]+=1
        m,n=factors[factor];lengths[f'{m}*phi^{n}']+=1
    assert seen==actual and dict(families)==model['named_families']
    return pts,E,{'brouwer_formula_source':'https://aeb.win.tue.nl/graphs/Perkel.html','vertices':57,'edges':171,'named_original_families':sorted(chosen),'witness_family_counts':dict(sorted(families.items())),'unit_factor_counts':dict(sorted(lengths.items()))}

def mesh_capsules():
    raw=json.loads(MESH.read_bytes())
    sym=json.loads(SYM.read_bytes())
    names={o['name']:o for o in json.loads(NAMED.read_bytes())['orbits']}
    rotations=sym['symmetry']['matrices']
    for m in rotations:
        rows=[tuple(map(scalar,row)) for row in m]
        for i,j in product(range(3),repeat=2):
            assert dot(rows[i],rows[j])==(ONE if i==j else ZERO)
        a,b,c=rows
        cross=tuple(sub(mul(b[(i+1)%3],c[(i+2)%3]),mul(b[(i+2)%3],c[(i+1)%3])) for i in range(3))
        assert dot(a,cross)==ONE
    cx=raw['connectorShape']; vids={i for f in cx['polygons'] for i in f}
    rows=[tuple(map(scalar,cx['vertices'][i])) for i in vids]
    cr=small([(neg(dot(v,v)),ONE) for v in rows])
    max_cr=(neg(cr[0]),ONE)
    assert ratio_less(max_cr,((Fraction(81,64),0),ONE))
    max_rr=(ZERO,ONE); max_offset=(ZERO,ONE); total=0
    for fam,tab in names.items():
        geom=raw['strutGeometries'][fam]
        mdir=tuple(map(scalar,geom['prototypeVector']));m2=dot(mdir,mdir)
        proto=tuple(map(scalar,tab['prototype']))
        orbit=[transform(m,proto) for m in rotations]
        assert any(mul(dot(r,mdir),dot(r,mdir))==mul(dot(r,r),m2) and sign(dot(r,mdir))>0 for r in orbit)
        used={i for f in geom['polygons'] for i in f}
        near=set(range(len(geom['vertices'])))-set(geom['fullScaleVertices'])-set(geom['halfScaleVertices'])
        far=set(geom['fullScaleVertices'])
        assert not far.intersection(geom['halfScaleVertices'])
        for i in used:
            off=tuple(map(scalar,geom['vertices'][i]))
            uu,ud=dot(off,off),dot(off,mdir)
            radial=(sub(mul(uu,m2),mul(ud,ud)),m2)
            assert ratio_less(radial,((Fraction(25,64),0),ONE))
            assert sign(sub((Fraction(25,4),0),uu))>0
            if i in near: assert sign(ud)>0
            if i in far: assert sign(ud)<0
            if ratio_less(max_rr,radial):max_rr=radial
            if ratio_less(max_offset,(uu,ONE)):max_offset=(uu,ONE)
        total+=len(used)
    return {'catalog_families':len(names),'proper_orthogonal_matrices':len(rotations),'connector_face_used_vertices':len(vids),'strut_face_used_vertices':total,'maximum_connector_radius_squared':pack_ratio(max_cr),'maximum_strut_transverse_radius_squared':pack_ratio(max_rr),'maximum_raw_offset_squared':pack_ratio(max_offset),'sufficient_minimum_centerline_length':'5'}

def nonincident(pts,edges):
    records={}
    def update(kind,pair,d):
        assert sign(d[1])>0 and sign(d[0])>0,(kind,pair,d)
        if kind not in records:records[kind]=[0,d,pair]
        r=records[kind];r[0]+=1
        if ratio_less(d,r[1]):r[1:]=[d,pair]
    for i,j in combinations(range(57),2):
        w=minus(pts[i],pts[j]);update('connector_connector',[i,j],(dot(w,w),ONE))
    cache={}
    for n,p in enumerate(pts):
        for h,(i,j) in enumerate(edges):
            d=point_segment(p,pts[i],pts[j]);cache[n,h]=d
            if n not in (i,j):update('connector_strut',[n,[i,j]],d)
    for h,g in combinations(range(len(edges)),2):
        i,j=edges[h];l,m=edges[g]
        if i in (l,m) or j in (l,m): continue
        options=[cache[i,g],cache[j,g],cache[l,h],cache[m,h]]
        interior=interior_segment_distance(pts[i],pts[j],pts[l],pts[m])
        if interior is not None:options.append(interior)
        update('strut_strut',[[i,j],[l,m]],small(options))
    for i,j in edges:
        w=minus(pts[i],pts[j]);update('strut_length',[i,j],(dot(w,w),ONE))
    counts={'connector_connector':1596,'connector_strut':9405,'strut_strut':13680,'strut_length':171}
    assert {k:v[0] for k,v in records.items()}==counts
    limits={'connector_connector':Fraction(9,4),'connector_strut':Fraction(7,4),'strut_strut':Fraction(5,4),'strut_length':Fraction(5)}
    out={}
    for k,(count,r,pair) in records.items():
        target=limits[k]**2
        phi_power=ONE
        for exp in range(50):
            margin_num=sub(mul(mul(phi_power,phi_power),r[0]),mul((target,0),r[1]))
            if sign(margin_num)>0: break
            phi_power=mul(phi_power,PHI)
        else:raise AssertionError('insufficient exponent range')
        prev=sub(mul(mul(phi_power,phi_power),r[0]),mul((target,0),mul(mul(PHI,PHI),r[1])))
        assert exp==0 or sign(prev)<=0
        out[k]={'count':count,'minimum_squared_unscaled':pack_ratio(r),'minimizing_indices':pair,'required_distance':str(limits[k]),'smallest_nonnegative_k_strict':exp,'squared_margin_at_own_k':pack_ratio((margin_num,r[1])),'squared_margin_one_power_lower':pack_ratio((prev,mul(mul(PHI,PHI),r[1]))) if exp else None}
    least=max(v['smallest_nonnegative_k_strict'] for v in out.values())
    for k,(count,r,pair) in records.items():
        u=ONE
        for _ in range(2*least):u=mul(u,PHI)
        s=sub(mul(u,r[0]),mul((limits[k]**2,0),r[1]))
        assert sign(s)>0
        out[k]['squared_margin_at_global_k']=pack_ratio((s,r[1]))
    return {'squared_distances_in_basis':['1','phi'],'pair_minima':out,'smallest_common_nonnegative_k_for_capsule_test':least}

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--out',type=Path,default=ROOT/'independent/compatible-nonincident.json');args=parser.parse_args()
    pts,edges,graph=inspect_model()
    report={'files':{str(p.relative_to(ROOT)):digest(p) for p in (MODEL,STRUTS,HIST,NAMED,SYM,MESH)},'graph_and_direction_checks':graph,'mesh_capsule_checks':mesh_capsules(),'strict_clearance_checks':nonincident(pts,edges)}
    args.out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report['strict_clearance_checks'],indent=2))
if __name__=='__main__':main()
