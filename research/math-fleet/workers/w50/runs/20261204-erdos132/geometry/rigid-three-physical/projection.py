"""Project individual full-palette observer words to the first split coordinate.

All divisions by forbidden affine-in-Y guards clear their leading denominators.
A retained univariate factor is only a necessary support, including conjugates.
"""
import json,sys,runpy
from pathlib import Path
from functools import lru_cache
from flint import fmpz_poly
P=Path(__file__).resolve().parent
E=runpy.run_path(str(P/'words.py'));R=E['R'];Z=E['Z'];Y=E['Y']

class Projection:
    def __init__(self,m,archive):
        self.frame=E['Frame'](m);self.red=self.frame.red
        self.raw=archive
        self.forms=[R.from_dict({(a,b,k):int(c) for a,b,k,c in row}) for row in archive['forms']]
        self.guard=[]
        for i in set(archive['guards']):
            F=self.forms[i]
            if F.degrees()[1]==1:
                a,b=self.ycoeff(F);self.guard.append((b,a))
    @staticmethod
    def ycoeff(F):
        coeffs=[{} for _ in range(1+F.degrees()[1])]
        for (i,j,k),c in F.to_dict().items():
            coeffs[int(j)][(int(i),0,int(k))]=c
        return [R.from_dict(t) for t in coeffs]
    @lru_cache(None)
    def saturate(self,i):
        F=self.forms[i]
        for A,B in self.guard:
            while F.degrees()[1]>0:
                coeff=self.ycoeff(F);n=len(coeff)-1
                if n==1:
                    c,b=coeff;rem=self.red(c*A-b*B);quot=b
                else:
                    assert n==2
                    c,b,a=coeff;rem=self.red(c*A**2-b*A*B+a*B**2);quot=self.red(a*A*Y+b*A-a*B)
                if rem:break
                assert quot;F=quot
        return F
    def rational_factors(self,F):
        if not F:return None
        if not F.degrees()[0]:return set()
        r=F.resultant(self.frame.phi,'w')
        assert r and r.degrees()[1]==0 and r.degrees()[2]==0
        p=fmpz_poly([r.to_dict().get((i,0,0),0) for i in range(1+r.degrees()[0])])
        return {tuple(map(int,h.coeffs())) for h,e in p.factor()[1]}
    @lru_cache(18000)
    def pair(self,i,j):
        f,g=self.saturate(i),self.saturate(j)
        if not f.degrees()[1]:return self.rational_factors(f)
        if not g.degrees()[1]:return self.rational_factors(g)
        return self.rational_factors(self.red(f.resultant(g,'y')))
    def row(self,rec):
        groups=sorted(rec['groups'],key=len);pieces=[];combined=set();unrestricted=False
        for i in groups[0]:
            f=self.saturate(i)
            support=None
            if not f.degrees()[1]:support=self.rational_factors(f)
            for gs in groups[1:]:
                if support is not None and not support:break
                union=set()
                for j in gs:
                    r=self.pair(min(i,j),max(i,j))
                    if r is None:union=None;break
                    union.update(r)
                if union is not None:support=union if support is None else support&union
            if support is None:unrestricted=True
            else:combined.update(support)
            pieces.append({'form':i,'unrestricted':support is None,'support':sorted(support or [],key=lambda k:(len(k),k))})
        return {'word':rec['word'],'pieces':pieces,'unrestricted':unrestricted,'support':sorted(combined,key=lambda k:(len(k),k))}
if __name__=='__main__':
    m,low,high=map(int,sys.argv[1:4]);q=json.loads((P/f'words-{m}.json').read_text());A=Projection(m,q)
    out=Path(sys.argv[4]);rows=[A.row(r) for r in q['words'][low:high]]
    raw={'model':m,'start':low,'end':min(high,len(q['words'])),'rows':rows}
    t=out.with_suffix('.tmp');t.write_text(json.dumps(raw,separators=(',',':'))+'\n');t.replace(out)
    print(m,low,len(rows),sum(r['unrestricted'] for r in rows),len({tuple(h) for r in rows for h in r['support']}))
