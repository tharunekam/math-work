import json,sys,time
from pathlib import Path
from fractions import Fraction
root=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(root/'fourteen'))
import fourteen as ff
import fewdist as fd
for r in json.load(open(sys.argv[2])):
    i=r['i'];p=tuple(r['w']);t=time.time()
    lengths,miss,note=ff.parametrise(p,r['basis'])
    factors,generic=ff.special_values(p,lengths,need=5)
    polys=sorted(factors,key=lambda q:(q.degree(),str(q.as_expr())))
    vals=[ff.at_value(p,lengths,q) for q in polys]
    vals += [fd.LengthSolution(p,qs) for qs in miss if all(v and qs.count(v)==1 for v in qs)]
    out={'i':i,'generic':generic,'chart':note,'factors':[[str(x) for x in reversed(q.all_coeffs())] for q in polys],'values':[s.to_json() for s in vals if s is not None and s.embeddings]}
    Path(f'flex13-{i}.json').write_text(json.dumps(out,separators=(',',':')))
    print(i,generic,len(polys),len(out['values']),round(time.time()-t,1),flush=True)
