"""Independently check graph-cycle decompositions encoded by the Alspach candidate."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re
import sys

pattern = re.compile(
    r'private theorem case(?P<index>\d+) : Realizes (?P<n>\d+) \(shape (?P=n) (?P<shape>\d+ \d+ \d+ \d+)\) :=\s+'
    r'verify_sound (?P=n) ⟨(?P<key>\d+,\d+,\d+,\d+)⟩\s+\[(?P<words>[\d,\s]+)\] \(by decide \+kernel\)'
)
def keys(n):
    budget = n * (n - 2) // 2
    for t in range((n - 10)//3 + 1):
        for f in range((n - 6)//2 + 1):
            for k in range(n - 4):
                p = max(0, budget - (n + 3*t + 4*f + k)) // 5
                if (k == 0 or k >= 6) and (n != 24 or f >= 2) and p >= 3 and 3*t + 4*f + 5*p + k + n == budget:
                    yield t,f,p,k

def check(src):
    text = src.read_text()
    found = defaultdict(list)
    for hit in pattern.finditer(text):
        i,n = int(hit['index']),int(hit['n'])
        key = tuple(map(int,hit['key'].split(',')))
        words = list(map(int,hit['words'].split(',')))
        assert key == tuple(map(int,hit['shape'].split()))
        found[n].append((i,key,words))
    assert sum(map(len, found.values())) == text.count('private theorem case'), 'Unparsed proof data'
    assert set(found) == {22,24,26}
    stats={}
    for n,rows in sorted(found.items()):
        assert [i for i,_,_ in rows] == list(range(len(rows)))
        assert [key for _,key,_ in rows] == list(keys(n)), f'Key coverage {n}'
        graph = set((v,w) for v,w in combinations(range(n),2) if v//2 != w//2)
        total = 0
        for i,(t,f,p,k),words in rows:
            lengths = [3]*t + [4]*f + [5]*p + ([k] if k else []) + [n]
            assert len(words) == len(lengths)
            used = Counter()
            for L,word in zip(lengths,words,strict=True):
                vertices = [((word>>(5*j)) & 31)%n for j in range(L)]
                assert len(set(vertices)) == L, (n,i,'repeated vertex',vertices)
                for a,b in zip(vertices,vertices[1:]+vertices[:1],strict=True):
                    edge = tuple(sorted([a,b]))
                    assert edge in graph, (n,i,'forbidden edge',edge)
                    used[edge] += 1
            assert set(used) == graph and set(used.values()) == {1}, (n,i,'coverage')
            total += len(lengths)
        stats[n] = {'keys':len(rows),'cycles':total,'edge_traversals':len(rows)*len(graph)}
    return dict(candidate_sha256=sha256(src.read_bytes()).hexdigest(),orders=stats)

if __name__ == '__main__':
    print(json.dumps(check(Path(sys.argv[1])),indent=2))
