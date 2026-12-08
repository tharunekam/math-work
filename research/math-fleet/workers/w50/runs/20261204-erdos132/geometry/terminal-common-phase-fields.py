"""Check common fifth-phase support of at least eight full observer words."""
from pathlib import Path
import json,sys
from functools import lru_cache
from importlib.util import spec_from_file_location,module_from_spec
def module(name,file):
    sp=spec_from_file_location(name,Path(__file__).with_name(file));m=module_from_spec(sp);sp.loader.exec_module(m);return m
ph=module('phase','circle-host-exact-phase-pairs.py');cp=module('fiber','circle-phase-point-fibers.py')
def terminal(data,roots,logs):
    words=data['words'];result=[]
    @lru_cache(None)
    def grade(k,part,weight):
        row=data['strong'][k];p,q=(tuple(data['polys'][j]) for j in row['pair']);J,P,Q=ph.field(p,q,weight,part);K=cp.FieldPolynomials(J)
        wild,atoms=cp.concurrent(K,P,Q,words,row['ids'])
        return {'unrestrictedIds':wild,'atoms':[{'ids':ids,'rPolynomial':[[str(c) for c in f.coeffs()] for f in poly]} for poly,ids in atoms]}
    for r in logs:
        k=r['k'];row=data['strong'][k];a,b=row['pair'];p=tuple(data['polys'][a]);q=tuple(data['polys'][b])
        for i,j,s,why in r['residual']:
            weight,factors=ph.pieces(p,q);v=ph.phase(roots[str(a)]['rootBoxes'][i],1)+weight*ph.phase(roots[str(b)]['rootBoxes'][j],(-1)**s);live=[t for t in factors if not ph.disc(t,v)];assert live
            evidence=[{'factor':list(map(str,t)),**grade(k,t,weight)} for t in live]
            result.append({'pairIndex':k,'roots':[i,j,s],'weight':weight,'pieces':evidence})
    return result
if __name__=='__main__':
    d,rr,folder,out=sys.argv[1:];base=Path(folder);logs=[v for f in sorted(base.glob('rows-*.json')) for v in json.loads(f.read_text())];res=terminal(json.loads(Path(d).read_text()),json.loads(Path(rr).read_text()),logs)
    Path(out).write_text(json.dumps(res,separators=(',',':'))+'\n');print(len(res),sum(any(q['atoms'] or len(q['unrestrictedIds'])>=8 for q in r['pieces']) for r in res))
