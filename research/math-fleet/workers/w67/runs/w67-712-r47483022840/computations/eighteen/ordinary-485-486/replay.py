"""Reconstruct every eighteen-point extremizer and compute the sharp arc bounds."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from hashlib import sha256
import gzip
import json
import sys

HERE=Path(__file__).resolve().parent

def load_packed(path,n,edges,count):
    num=n*(n-1)*(n-2)//6
    size=(num+7)//8
    buf=gzip.decompress(path.read_bytes())
    assert len(buf)==count*size
    words=[format(int.from_bytes(buf[i:i+size],'little'),f'0{num}b')[::-1]
           for i in range(0,len(buf),size)]
    assert len(set(words))==count
    check_words(words,n,edges)
    return words

def check_words(words,n,edges):
    ix={t:i for i,t in enumerate(combinations(range(n),3))}
    quads=[sum(1<<ix[t] for t in combinations(q,3)) for q in combinations(range(n),4)]
    for w in words:
        assert len(w)==len(ix) and w.count('1')==edges
        m=int(w[::-1],2)
        assert all(m&q!=q for q in quads)

def verify():
    parents=load_packed(HERE/'markstrom-405.gz',17,405,2028)
    previous=load_packed(HERE/'catalog485.gz',18,485,823)
    def perform(cmd,words):
        res=run(cmd,input=''.join(w+'\n' for w in words),capture_output=True,text=True,check=True)
        return res.stdout.splitlines(),res.stderr.strip()
    with TemporaryDirectory() as dd:
        t=Path(dd)
        for name,compiler,src,standard in [('regular','c++','regular.cpp','c++20'),('unique','c++','unique.cpp','c++20'),
                           ('arcs','cc','arc-filter.c','c11')]:
            run([compiler,'-O3','-std='+standard,HERE/src,'-o',t/name],check=True)
        models,count=perform([t/'regular'],parents)
        assert len(models)==48 and count=='parents 2028 nodes 1304312 labelled_extensions 48'
        check_words(models,18,486)
        representatives,isos=perform([t/'unique','18'],models)
        assert len(representatives)==16 and isos=='words=48 types=16 comparisons=32'
        output=dict(regular=count,isomorphism=isos)
        for edges,band,targets,counts in [(486,representatives,[108,109],[16,0]),(485,previous,[107,108,109],[823,780,0])]:
            for target,expected in zip(targets,counts):
                selected,st=perform([t/'arcs','18',str(target)],band)
                assert len(selected)==expected and set(selected)<=set(band)
                output[f'{edges}/{target}']=st
        output['labelled_sha256']=sha256(('\n'.join(models)+'\n').encode()).hexdigest()
        output['representatives_sha256']=sha256(('\n'.join(representatives)+'\n').encode()).hexdigest()
        print(json.dumps(output,indent=2))
        ref=HERE/'receipt.json'
        if ref.exists():assert output==json.loads(ref.read_text())

if __name__=='__main__':verify()
