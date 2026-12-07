import json,sys
from fractions import Fraction as F
from pathlib import Path
from verify_deficient_cover import read,PINS
from verify_strict_joins import adjacent
D=Path(__file__).resolve().parent
def check(path):
    p=json.loads((D/path).read_bytes());flag=p['flag'];src=read(f'sharp-joins-{flag}.json',PINS[flag]);ids=src['sharp']+p['extra'];V=[src['extremeRays'][i]for i in ids];S=list(map(sum,V));sites=src['sites']
    E=[(i,j)for i,a in enumerate(sites)for j,b in enumerate(sites)if adjacent(a,b)]
    n=len(V);g=[[F(0)for i in range(n)]for j in range(n)];total=0
    for r in p['lottery']:
        t=F(r['weight']);assert t>0 and len(r['codes'])==n;total+=t;y=[]
        for c,v,s in zip(r['codes'],V,S):
            m,h=divmod(c,13);assert type(c)is int and 0<=m<4096 and not (m>>h)&1
            z=[2*a*((m>>j)&1)for j,a in enumerate(v)]
            if h<12:z[h]=s-sum(z)
            assert sum(z)==s and all(0<=b<=2*a for a,b in zip(v,z));y.append(z)
        for i in range(n):
            for j in range(i+1):g[i][j]+=t*F(25*sum(y[i][a]*y[j][b]for a,b in E),4*S[i]*S[j])
    assert total==1 and all(g[i][j]<=1 for i in range(n)for j in range(i+1))
    return {'sites':sites,'sharp':src['sharp'],'other':p['extra'],'source_sha256':PINS[flag],'original_common_tables':len(p['lottery']),
            'exact_mixed_tests':n*(n+1)//2,'nonsharp_diagonal_gaps':[str(1-g[i][i])for i in range(len(src['sharp']),n)]}
if __name__=='__main__':print(json.dumps(check(sys.argv[1]),indent=2))
