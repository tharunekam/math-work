"""Direct bit-mask replay of every exported strict improvement; no search code."""
from pathlib import Path
from itertools import combinations
from datetime import datetime,timezone
from collections import Counter
import hashlib,json,time
ROOT=Path(__file__).resolve().parent


def main():
    start=time.monotonic();source=ROOT/'q5-fixed-facet-search-receipt.json';dat=json.loads(source.read_text())
    edges=[(v,v^(1<<i))for v in range(32)for i in range(5)if not(v>>i)&1];index={e:k for k,e in enumerate(edges)}
    A=[(v,v^(1<<i))for v in range(16)for i in range(4)if not(v>>i)&1]
    h0=[1<<index[e]for e in A];h1=[1<<index[a+16,b+16]for a,b in A];vert=[1<<index[v,v+16]for v in range(16)]
    stars=[sum(1<<k for k,e in enumerate(edges)if v in e)for v in range(32)]
    directions=[];dirfull=[]
    for i in range(5):
        def ins(v):return(v&((1<<i)-1))|((v>>i)<<(i+1))
        choices=[1<<index[ins(v),ins(v)|(1<<i)]for v in range(16)];directions.append(choices);dirfull.append(sum(choices))
    faces=[]
    for i,j in combinations(range(5),2):
        for v in range(32):
            if v&((1<<i)|(1<<j)):continue
            a,b,c,d=v,v^(1<<i),v^(1<<j),v^(1<<i)^(1<<j)
            e=[1<<index[tuple(sorted(pair))]for pair in [(a,b),(a,c),(b,d),(c,d)]]
            faces.append((sum(e),e[0]|e[3],e[1]|e[2]))
    def expand(mask,table):
        value=0
        while mask:
            bit=mask&-mask;value|=table[bit.bit_length()-1];mask^=bit
        return value
    def calc(mask):
        E=sum((mask&s).bit_count()**2 for s in stars);m=mask.bit_count();D=0
        for f,p,q in faces:
            z=mask&f;assert z!=f;D+=int(z==0)-int(z==p or z==q)
        assert 2*D==E-10*m+160
        return m,E,D
    modes=Counter();maxgain=0;certs=0
    for case in dat['records']:
        base=expand(case['fixed'],h0)|expand(case['sites'],vert)
        codes=case['improving_direction_certificates']
        assert len(codes)+case['positive_D_direction_normal']==case['positive_D_and_saturated']
        assert len({c[0]for c in codes})==len(codes)
        for varying,i,choice in codes:
            old=base|expand(varying,h1);new=(old&~dirfull[i])|expand(choice,directions[i])
            m,E,D=calc(old);nm,nE,nD=calc(new)
            assert m>=40 and D>0 and(nm,-nE)>(m,-E)
            modes['edge_count_gain'if nm>m else'equal_count_energy_drop']+=1
            maxgain=max(maxgain,nm-m);certs+=1
    receipt={'status':'PASS','checked_at_utc':datetime.now(timezone.utc).isoformat(),
             'scope':'Direct original/replacement face, edge and energy replay of every positive-D saturated completion rejected by an explicit direction move.',
             'conditional_cases':len(dat['records']),'candidate_move_certificates':certs,'move_types':dict(modes),
             'largest_edge_gain':maxgain,'seconds':time.monotonic()-start,
             'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (ROOT/'q5-fixed-facet-moves-direct-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
if __name__=='__main__':main()
