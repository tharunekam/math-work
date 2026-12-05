"""Read back one CI archive, including every emitted census row, projective ordinate and skip."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import argparse,gzip,json
from shard import parse

def audit(archive,digest,head,first,last):
    assert sha256(archive.read_bytes()).hexdigest()==digest
    results=[]
    with ZipFile(archive) as z:
        files=z.namelist()
        assert len(files)==len(set(files)) and all('/' not in item and item not in {'.','..'} for item in files)
        assert z.read('source.txt').decode().strip()==head
        deps=set(z.read('packages.txt').decode().lower().splitlines())
        assert {'sympy==1.14.0','mpmath==1.3.0'}<=deps and z.read('compiler.txt')
        for a in range(first,last+1):
            s=json.loads(z.read(f'a{a}-summary.json'));assert (s['a'],s['B'],s['X'],s['C'],s['threshold'])==(a,1024,32768,10**11,3)
            def decode(key):
                d=s[key];blob=z.read(d['file']);raw=gzip.decompress(blob)
                assert sha256(blob).hexdigest()==d['gzip_sha256'] and sha256(raw).hexdigest()==d['raw_sha256']
                return raw.decode()
            rich,f=parse(decode('census'),a,s['B'],s['X'],s['C'],3)
            assert all(s[k]==v for k,v in f.items())
            rows=[json.loads(line) for line in decode('projection').splitlines()]
            assert len(rich)==len(rows)==len({tuple(row['abc']) for row in rows})
            hist=Counter();skips=[];five=[]
            for row in rows:
                j,b,c=row['abc'];assert j==a and (b,c) in rich
                if row['status']=='budget_skipped':skips.append(row['abc']);continue
                assert row['status']=='completed' and int(row['bound'])==10**100
                marks=row['marks']; xs=[x for x,y in marks]
                assert xs==sorted(set(xs)) and [x for x in xs if x<=s['X']]==rich[b,c]
                assert all(0<x<=10**100 and y>0 and y*y==(1+a*x)*(1+b*x)*(1+c*x) for x,y in marks)
                hist[len(xs)]+=1
                if len(xs)>=5:five.append(row)
            assert s['five_or_more']==five and s['skips']==skips
            assert {int(k):v for k,v in s['projection_histogram'].items()}==hist
            results.append(dict(a=a,**f,projections=sum(hist.values()),histogram=dict(hist),skips=skips,five_or_more=five))
    return dict(source=head,artifact_sha256=digest,first=first,last=last,slopes=results)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('archive',type=Path);p.add_argument('sha256');p.add_argument('commit');p.add_argument('first',type=int);p.add_argument('last',type=int)
    t=p.parse_args();print(json.dumps(audit(t.archive,t.sha256,t.commit,t.first,t.last),indent=2))
