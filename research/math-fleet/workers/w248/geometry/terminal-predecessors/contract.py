import argparse
import base64
from collections import Counter, defaultdict
import gzip
import hashlib
import json
from pathlib import Path


def packets(files):
    for file in files:
        if file.suffix == '.jsonl':
            data = file.read_text().splitlines()
        else:
            obj = json.loads(file.read_bytes())
            raw = gzip.decompress(base64.b64decode(obj['gzip_base64']))
            assert hashlib.sha256(raw).hexdigest() == obj['sha256']
            data = raw.splitlines()
        for line in data:
            x = json.loads(line)
            if x['n'] >= 4 and x['n'] % 2 == 0:
                yield x


def inspect(entry):
    n = entry['n']
    H = entry['signed']
    terminal = set(map(tuple, entry['terminal']))
    assert len(terminal) == H[-1]
    def neg(v):
        return tuple(-x % n for x in v)
    def inv(v):
        a,b,c,d = v
        return (d,-b%n,-c%n,a)
    def canon(v):
        return min(v, neg(v))
    def right(v):
        a,b,c,d = v
        return [(b,-a%n,d,-c%n),(-b%n,a,-d%n,c),
                (a,(a+b)%n,c,(c+d)%n),(a,(b-a)%n,c,(d-c)%n)]
    def left(v):
        return [inv(w) for w in right(inv(v))]
    X = {canon(v) for v in terminal if neg(v) in terminal}
    split = terminal - X - set(map(neg,X))
    assert all(v[0]*v[3]%n-v[1]*v[2]%n in (1,1-n) for v in terminal)
    assert set(map(inv,terminal)) == terminal
    contacts = defaultdict(set)
    edges = defaultdict(list)
    for x in X:
        neigh = {canon(v) for v in right(x)}
        assert len(neigh)==3
        for y in neigh:
            contacts[y].add(x)
    for y, xs in contacts.items():
        assert len(xs) in (1,2)
        if len(xs) == 2:
            x,z = xs
            edges[x].append(z)
            edges[z].append(x)
    seen = set()
    components=[]
    for x in sorted(X):
        if x in seen:
            continue
        queue=[x];seen.add(x);vertices=0;deg=0
        while queue:
            p=queue.pop()
            vertices+=1; deg+=len(edges[p])
            for other in edges[p]:
                if other not in seen:
                    seen.add(other);queue.append(other)
        components.append([vertices,deg//2-vertices+1])
    mixed = sum(any(canon(v) in X for v in right(right(x)[0])[2:]) for x in X)
    R = {u for v in terminal for u in right(v)}
    L = {u for v in terminal for u in left(v)}
    assert not (R & terminal) and len(R|L)<=H[-2] and len(R)==len(L)
    return dict(n=n,D=len(H)-1,T=len(terminal),P=H[-2],PP=H[-3],
                t=len(X),s=len(split),shared=sum(len(v)==2 for v in contacts.values()),
                mixed=mixed,deg=[sum(len(edges[x])==j for x in X) for j in range(4)],
                comps=sorted(components,reverse=True),Y=len(contacts),R=len(R),
                B=len(R|L))


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('files',type=Path,nargs='+')
    args=parser.parse_args()
    data={x['n']:inspect(x) for x in packets(args.files)}
    for n,v in sorted(data.items()):
        print(json.dumps(v,separators=(',',':')))
