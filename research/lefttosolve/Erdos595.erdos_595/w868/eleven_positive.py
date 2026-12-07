"""Verify positive witnesses for the eleven-vertex K4-free chromatic catalogue."""
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
import argparse, hashlib, json

def graph6(word):
    raw = [ord(c)-63 for c in word]
    n = raw[0]
    if n != 11 or len(raw) != 1 + (n*(n-1)//2+5)//6:
        raise ValueError("expected an eleven-vertex graph6 code")
    adj = [0]*n
    t = 0
    for b in range(n):
        for a in range(b):
            if raw[1+t//6] >> (5-t%6) & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
            t += 1
    return adj

def word(adj):
    bits = [(adj[a] >> b) & 1 for b in range(len(adj)) for a in range(b)]
    bits += [0]*(-len(bits)%6)
    codes = [sum(bit << (5-k) for k,bit in enumerate(bits[j:j+6])) for j in range(0,len(bits),6)]
    return ''.join(chr(63+x) for x in [len(adj),*codes])

def clique_free(adj):
    for a,b,c,d in combinations(range(len(adj)),4):
        if all(adj[i] >> j & 1 for i,j in combinations((a,b,c,d),2)):
            return False
    return True

def chromatic_test(adj,k):
    available = [2**k-1]*len(adj)
    def go(left,allowed):
        if left == 0:return True
        vertex = min((i for i in range(len(adj)) if left>>i&1),
                     key=lambda i: allowed[i].bit_count())
        choices = allowed[vertex]
        while choices:
            color=choices & -choices
            choices ^= color
            updated = allowed.copy()
            for w in range(len(adj)):
                if adj[vertex] >> w & 1:updated[w] &= ~color
            if go(left^(1<<vertex),updated):return True
        return False
    return go((1<<len(adj))-1,available)

def invariant(adj):
    # The coefficient at (k,e,t) counts induced k-sets having e edges and t triangles.
    n=len(adj);end=1<<n
    edges=[0]*end
    triangles=[0]*end
    counts=Counter()
    for mask in range(1,end):
        bit=mask & -mask
        v=bit.bit_length()-1
        tail=mask^bit
        neighbors=tail & adj[v]
        edges[mask]=edges[tail]+neighbors.bit_count()
        triangles[mask]=triangles[tail]+edges[neighbors]
        counts[(mask.bit_count(),edges[mask],triangles[mask])]+=1
    return tuple(sorted(counts.items()))

def positives(words):
    signatures=set();distribution=Counter()
    for code in words:
        rows=graph6(code)
        if not clique_free(rows) or chromatic_test(rows,4) or not chromatic_test(rows,5):
            raise ValueError("invalid positive witness "+code)
        fingerprint=invariant(rows)
        if fingerprint in signatures:
            raise ValueError("two witnesses have indistinguishable subgraph data")
        signatures.add(fingerprint)
        distribution[sum(s.bit_count() for s in rows)//2]+=1
    return sorted(distribution.items())

def produce(seed_file):
    queue=deque();seen={};rows=seed_file.read_text().splitlines()
    def insert(g):
        if not clique_free(g):return
        sig=invariant(g)
        if sig not in seen:
            seen[sig]=word(g);queue.append(g)
    for s in rows:
        a=graph6(s)
        if clique_free(a) and not chromatic_test(a,4):insert(a)
    while queue:
        a=queue.popleft()
        for i,j in combinations(range(11),2):
            if a[i]>>j&1:continue
            changed=a.copy()
            changed[i]|=1<<j;changed[j]|=1<<i
            insert(changed)
    return sorted(seen.values())

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--seeds',type=Path)
    a.add_argument('certificate',type=Path)
    args=a.parse_args()
    if args.seeds:
        codes=produce(args.seeds)
        args.certificate.write_text('\n'.join(codes)+'\n')
    else:codes=args.certificate.read_text().splitlines()
    print(len(codes),positives(codes),flush=True)
