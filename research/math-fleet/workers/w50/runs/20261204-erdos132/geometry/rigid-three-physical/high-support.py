"""Project exact four-new star intersection classes to rational marker polynomials."""
import json,sys,hashlib
from pathlib import Path
from math import lcm
from flint import fmpz_mpoly_ctx,fmpz_poly as ZP
P=Path(__file__).resolve().parent;M=fmpz_mpoly_ctx.get(('x','w'))
models=json.loads((P.parent/'center-four-rim/low-angular-models.json').read_text())
def run(m,c):
    f=P/f'high-stars-{m}.json';packet=next(r for r in json.loads(f.read_text()) if r['chart']==c)
    assert packet['model']==m and packet['isolatedByHighStars']
    order=models[m]['torsion'];phi=M.from_dict({(0,i):int(v) for i,v in enumerate(ZP.cyclotomic(order)) if v})
    def norm(Q):
        A=[t.split('/') for t in Q];den=lcm(*(int(t[1]) for t in A));coeff={}
        for i,(vals,b) in enumerate(A):
            for j,v in enumerate(map(int,vals.split(','))):
                if v:coeff[i,j]=v*(den//int(b))
        f=M.from_dict(coeff);z=f.resultant(phi,'w');d=z.to_dict();v=ZP([d.get((i,0),0) for i in range(1+z.degrees()[0])]);assert v
        return [tuple(map(int,g.coeffs())) for g,e in v.factor()[1]]
    counts={}
    for r in packet['quadratics']:
        for h in norm(r['coefficients']):counts.setdefault(h,set()).update(r['words'])
    generic=packet['counts']['generic'];need=packet['highRequired']
    candidates={h for h,S in counts.items() if len(S)+generic>=need}
    for q in packet['genericWalls']:candidates.update(norm(q))
    return dict(model=m,chart=c,source='high-star-exact.js',highPacketSHA256=hashlib.sha256(f.read_bytes()).hexdigest(),
       highRequired=need,possibleGeneric=generic,genericRationalCap=packet['genericCompatible'],
       otherGeneric=packet['undetermined'],carrierCount=len(packet['quadratics']),walls=len(packet['genericWalls']),
       polynomials=sorted(candidates,key=lambda h:(len(h),h)))
if __name__=='__main__':
    m=int(sys.argv[1]);c=sys.argv[2];r=run(m,c);o=P/f'seven-{m}-{c}.json'
    o.write_text(json.dumps(r,separators=(',',':'))+'\n')
    print(m,c,'high-only',len(r['polynomials']),flush=True)
