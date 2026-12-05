"""Prove symbolic coverage of all rooted rows directly from a four-way decision DAG.

Each leaf carries its actual forbidden/model embedding and colour permutation.
The only constraints assumed about the row are the values assigned on the path.
The direct full-row witness tables are never read by this verifier.
"""
import hashlib
import json
import lzma
from pathlib import Path
import sys
from check_witnesses import read_models

p=Path(__file__).resolve().parent
models=read_models(p/'models.tsv')

def validate_leaf(n,parent,word):
    m,kind,edges,_=models[word&65535]
    if not 4<=m<=n or not (kind=='F' or m==n):raise ValueError('ineligible model')
    sites=[(word>>(16+4*i))&15 for i in range(m)]
    palette=[(word>>(52+2*c))&3 for c in range(4)]
    if len(set(sites))!=m or max(sites)>=n or len(set(palette))!=4:raise ValueError('invalid injection')
    mask=0;value=0
    for (i,j),c in edges:
        a,b=sorted((sites[i],sites[j]));observed=palette[c]
        if b==n-1:
            mask|=3<<(2*a);value|=observed<<(2*a)
        elif parent[a][b]!=observed:raise ValueError('wrong fixed parent colour')
    return mask,value

def check_level(n):
    parents=[m[3] for m in models if m[0]==n-1 and m[1]=='K'];archive=p/f'cubes-{n}.jsonl.xz';node_total=leaf_total=visits=covered=0
    with lzma.open(archive,'rt') as data:
        for parent in parents:
            root,words,nodes=json.loads(next(data));leaves=[validate_leaf(n,parent,w) for w in words]
            if not words or not isinstance(root,int) or not -len(words)<=root<len(nodes):raise ValueError('invalid root')
            for i,record in enumerate(nodes):
                if len(record)!=5 or not 0<=record[0]<n-1 or any(not isinstance(v,int) or not -len(words)<=v<i for v in record[1:]):raise ValueError('cyclic or invalid decision')
            def visit(ref,mask,value):
                nonlocal visits
                if ref<0:
                    need,const=leaves[-ref-1]
                    if (mask&need)!=need or (value&need)!=const:raise ValueError('leaf assumes an unassigned colour')
                    visits+=1;return 4**(n-1-mask.bit_count()//2)
                i,*kids=nodes[ref];bits=3<<(2*i)
                if mask&bits:raise ValueError('repeated path coordinate')
                return sum(visit(child,mask|bits,value|(c<<(2*i))) for c,child in enumerate(kids))
            assignments=visit(root,0,0)
            if assignments!=4**(n-1):raise ValueError('wrong covering weight')
            covered+=assignments;node_total+=len(nodes);leaf_total+=len(words)
        if next(data,None) is not None:raise ValueError('extra parent DAG')
    print(f'n={n} rows={covered} distinct_decisions={node_total} distinct_leaf_embeddings={leaf_total} unfolded_leaves={visits} archive_bytes={archive.stat().st_size} sha256={hashlib.sha256(archive.read_bytes()).hexdigest()}',flush=True)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Use Python assertions when reading the source catalogue')
    for n in map(int,sys.argv[1:]):check_level(n)
