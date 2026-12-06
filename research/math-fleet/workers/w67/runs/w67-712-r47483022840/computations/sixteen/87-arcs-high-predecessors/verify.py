"""Replay the high-parent exclusion at 334 ordinary triples and 87 arcs."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import tempfile

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('ordinary',type=Path,help='directory containing ordinary274.txt and ordinary275.txt')
    args=parser.parse_args()
    src=Path(__file__).resolve().parent
    def run(*args,**kw):
        return subprocess.run([str(a)for a in args],check=True,**kw)
    data=[]
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        for lang,source,name in [('gcc','joint-filter.c','filter'),('g++','enum15.cpp','orient'),('g++','direct15.cpp','direct')]:
            run(lang,'-O3','-march=native',*(['-std=c++20']if lang=='g++'else []),src/source,'-o',work/name)
        for e,classes,qual,dirs,counts in [(274,280,265,10268,(99782686,6314873577,3933890835)),(275,8,8,283,(5908093,386454660,662882220))]:
            rosters=args.ordinary/f'ordinary{e}.txt'
            inputs=rosters.read_text().splitlines()
            triples=list(combinations(range(15),3))
            for word in inputs:
                assert len(word)==455 and set(word)=={'0','1'} and word.count('1')==e
                h={t for t,b in zip(triples,word) if b=='1'}
                assert all(any(t not in h for t in combinations(q,3))for q in combinations(range(15),4))
            assert len(set(inputs))==len(inputs)==classes
            parent=work/'parents';orient=work/'rows';child=work/'child'
            with rosters.open('rb')as inp,parent.open('wb')as out:
                run(work/'filter',15,72,31,stdin=inp,stdout=out,stderr=subprocess.PIPE)
            assert len(parent.read_text().splitlines())==qual
            with parent.open('rb')as inp:
                run(work/'orient',455-e-31,orient,stdin=inp,stdout=subprocess.DEVNULL)
            rows=orient.read_text().splitlines()
            assert len(rows)==len(set(rows))==dirs
            arc_holes=Counter()
            for l in rows:
                _,*r=map(int,l.split())
                a=sum(x.bit_count()for x in r)
                h=455-e-sum(x.bit_count()*(x.bit_count()-1)//2 for x in r)
                arc_holes[f'{a}/{h}']+=1
            proc=run(work/'direct',parent,orient,child,stdout=subprocess.PIPE)
            stat={key:int(v)for key,v in (s.split('=') for s in proc.stdout.decode().strip().split())}
            assert tuple(stat[k]for k in ('incoming','outgoing','repairs'))==counts
            assert stat['rows']==dirs and stat['valid']==stat['distinct_words']==0 and not child.read_bytes()
            data.append({'edges':e,'ordinary_classes':classes,'ordinary_sha256':sha256(rosters.read_bytes()).hexdigest(),
                         'qualifying_parent_classes':qual,'parent_sha256':sha256(parent.read_bytes()).hexdigest(),
                         'direction_sha256':sha256(orient.read_bytes()).hexdigest(),
                         'arc_hole_histogram':dict(sorted(arc_holes.items())),'direct':stat})
    print(json.dumps(data,indent=2))
if __name__=='__main__':main()
