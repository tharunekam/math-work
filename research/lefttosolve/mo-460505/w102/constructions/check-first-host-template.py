"""Apply the published two-fragment obstruction to every first-host placement of sample 227."""
import hashlib
import itertools
import json
from pathlib import Path
import runpy
import tempfile

ROOT=Path(__file__).resolve().parent
driver=runpy.run_path(str(ROOT/'screen-one-bose-orbit.py'))
proof=runpy.run_path(str(ROOT/'verify-sample-227-one-host.py'))
certificate=json.loads((ROOT/'sample-227-one-host-obstruction.json').read_text())
add,sub,neg,proj,encode=(proof[k] for k in ('add','sub','neg','proj','encode'))
base=driver['make_base'](227)
D={1:0,2:0}
for vectors in base['long_orbit_seeds']:
    xs=[encode(x) for x in vectors]
    value=add(xs[0],add(xs[1],xs[2]))
    for x,y in itertools.combinations(xs,2):
        d=sub(x,y)
        for q in (d,neg(d)):
            if D.setdefault(q,value)!=value: raise ValueError('Conflicting base defect')

required={}
for key in ('first_joins','second_joins','joint_hull_joins'):
    for x,y,z in certificate[key]:
        d=proj(sub(x,y))
        t=add(x,add(y,z))
        if required.setdefault(d,t)!=t: raise ValueError('Inconsistent proof trace')
if len(set(certificate['joint_hull_points']))!=28:raise ValueError('Missing forced point')
template={d:v for d,v in required.items() if D.get(d)!=v}
for d in template:
    if d in D:raise ValueError('Template incompatible with bare sample')

chosen=[]
order=[]
with tempfile.TemporaryDirectory() as directory:
    p=Path(directory)/'base.json'; p.write_text(json.dumps(base))
    obj,options=driver['options_after'](p,[])
    orbit=min(options,key=lambda i:(len(options[i]),i))
    if orbit!=0:raise ValueError('Expected orbit zero for bare sample 227')
    for _,short,_,v,a in sorted(options[orbit],key=lambda t:(t[3],t[4])):
        hole=obj['holes'][orbit]
        first=obj['line'](hole,a)&~(1<<a)
        second=obj['line'](a,v)&~(1<<v)
        G1=[encode(obj['PG'][i]) for i in obj['names'](first)]
        G2=[encode(obj['PG'][i]) for i in obj['names'](second)]
        S=[encode(obj['PG'][i]) for i in obj['names'](short)]
        av,vv=encode(obj['PG'][a]),encode(obj['PG'][v])
        for sa,sv in itertools.product(range(2),repeat=2):
            order.append([v,a,sa,sv])
            extra={**dict.fromkeys(G1,neg(av) if sa else av),
                   **dict.fromkeys(G2,neg(vv) if sv else vv),**dict.fromkeys(S,0)}
            if not all(extra.get(d)==t for d,t in template.items()):continue
            table={**D,**extra,**{neg(d):t for d,t in extra.items()}}
            def nonlinear(seed):
                x,y,z=seed
                return len({x,y,z})==3 and any(d in table and table[d]!=add(x,add(y,z))
                   for d in (sub(x,y),sub(y,z),sub(z,x)))
            if not all(nonlinear(certificate[k]) for k in ('first_seed','second_seed')):
                continue
            chosen.append({'case_id':len(order),'placement':[v,a,sa,sv],
                           'host':{'orbit':0,'vertex_a':list(obj['PG'][a]),'vertex_v':list(obj['PG'][v]),'signs':[sa,sv]}})
if len(order)!=4212 or len(set(map(tuple,order)))!=4212:raise ValueError('Incomplete signed domain')
frozen=json.loads((ROOT/'sample-227-one-orbit.json').read_text())
if not any(x['host']==frozen['hosts'][0] for x in chosen):raise ValueError('Known impossible host missing')
digest=lambda b:hashlib.sha256(b).hexdigest()
print(json.dumps({'sample_index':227,'orbit':0,'base_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
  'certificate_commit':'228709f60e4565ab1e85a8ee087317df31b7a70b',
  'case_convention':'1-based in lexicographic (vertex_v projective index, vertex_a projective index, sign_a, sign_v)',
  'ordered_placements_sha256':digest(json.dumps(order,separators=(',',':')).encode()),
  'signed_placements':len(order),'additional_projective_defects_required_by_trace':template,
  'excluded_by_fixed_template':len(chosen),'unclassified_by_fixed_template':len(order)-len(chosen),
  'excluded':chosen},indent=2))
