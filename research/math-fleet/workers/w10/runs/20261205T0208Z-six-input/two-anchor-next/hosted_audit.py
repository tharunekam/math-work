"""Check returned archive bytes, all source bindings, local inverse agreement and deep ordinates."""
import argparse,gzip,json
from collections import Counter
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
base=Path(__file__).resolve().parent
def audit(file,digest,head,pair):
    assert sha256(file.read_bytes()).hexdigest()==digest
    a,b=map(int,pair.split('-'))
    with ZipFile(file) as z:
        names=set(z.namelist())
        assert all(not k.startswith('/') and '..' not in Path(k).parts for k in names)
        assert z.read('source.txt').decode().strip()==head
        assert 'sympy==1.14.0' in z.read('packages.txt').decode().lower().splitlines()
        for d in (pair,'pilot-'+pair):
            for line in z.read(d+'/SHA256SUMS').decode().splitlines():
                expected,n=line.split('  ');assert sha256(z.read(d+'/'+n)).hexdigest()==expected
            req=json.loads(z.read(d+'/request.json'))
            assert req['event_commit']==head and req['pair']==pair
            for n,h in req['source_sha256'].items():assert sha256((base/n).read_bytes()).hexdigest()==h
        def data(n):return gzip.decompress(z.read(pair+'/'+n))
        for n in ['anchor-pairs.jsonl.gz','coefficients.jsonl.gz','support.jsonl.gz']:
            local=base/'local-screen'/pair/n
            if local.exists():
                assert data(n)==gzip.decompress(local.read_bytes())
        inp={c:pts for c,pts,remaining in map(json.loads,data('support.jsonl.gz').splitlines())}
        rows=[json.loads(l) for l in data('deep.jsonl.gz').splitlines()]
        s=json.loads(z.read(pair+'/summary.json'))
    assert len(inp)==len(rows)==len({r['abc'][2] for r in rows})
    hist=Counter();supp=Counter();six=[]
    for r in rows:
        p,q,c=r['abc'];assert (a,b)==(p,q) and c in inp
        if r['status']!='completed':
            assert c>10**18 and len(inp[c])==2 and r['status']=='larger_with_only_two_small_marks'
            supp[r['status']]+=1;continue
        assert int(r['bound'])==10**100
        m=r['marks'];assert [k for k in m if k[0]<=10**6]==inp[c]
        assert all(1<=x<=10**100 and y*y==(a*x+1)*(b*x+1)*(c*x+1) for x,y in m)
        hist[len(m)]+=1
        if len(m)>=6:six.append(dict(abc=[a,b,c],marks=m))
    assert s['deep']['required_complete']==sum(hist.values())==sum(c<=10**18 for c in inp)
    assert s['deep']['six']==six and dict(supp)==s['deep']['other_status']
    assert dict(hist)=={int(k):v for k,v in s['deep']['deep_histogram'].items()}
    assert s['inverse']['anchor_pair_checks']==31626 and s['inverse']['distinct_coefficients']==len(inp)
    return dict(pair=[a,b],archive_sha256=digest,source=head,models=len(rows),deep_count=sum(hist.values()),deep_histogram=dict(hist),large_two_mark_only=sum(supp.values()),six=six)
if __name__=='__main__':
    q=argparse.ArgumentParser();q.add_argument('file',type=Path);q.add_argument('digest');q.add_argument('head');q.add_argument('pair');v=q.parse_args();print(json.dumps(audit(v.file,v.digest,v.head,v.pair),indent=2))
