"""Compare signed sphere packets, full translation profiles and terminal matrices."""
import base64
import gzip
import hashlib
import json
import sys
from pathlib import Path


def order(n):
    value=n**3
    left=n
    for p in range(2,n+1):
        if left%p==0:
            value=value//(p*p)*(p*p-1)
            while left%p==0:left//=p
    return value


def records(root):
    rows={}
    for p in Path(root).glob('signed-row-fibers-*.json'):
        packet=json.loads(p.read_text())
        raw=gzip.decompress(base64.b64decode(packet['gzip_base64']))
        assert hashlib.sha256(raw).hexdigest()==packet['sha256']
        for line in raw.splitlines():
            r=json.loads(line)
            r.pop('elapsed_ms',None)
            rows[r['n']]=r
    return rows


if __name__=='__main__':
    archived=records(sys.argv[1])
    seen=[]
    for line in open(sys.argv[2]):
        q=json.loads(line)
        n=q['n']
        q.pop('elapsed_ms',None)
        assert q['violation'] is None and q['order']==order(n)==sum(q['signed'])
        assert 2*sum(q['projective'])==q['order']
        assert len(q['translation_distances'])==len(q['rotated_translation_distances'])==n
        terminal=set(map(tuple,q['terminal']))
        assert len(q['terminal'])==len(terminal)==q['signed'][-1]
        assert all((a*d-b*c)%n==1 for a,b,c,d in terminal)
        if n<=1220:assert q==archived[n]
        seen.append(n)
    assert seen==list(range(int(sys.argv[3]),int(sys.argv[4])+1))
