"""Identify which stored five-site loci occur in explicit small lattice eight-shapes."""
from screen_five_four import reps
from classify_k5_three import canonical_colors,perms,edges
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from sympy import symbols,Poly,QQ
from pathlib import Path
import json,subprocess,tempfile
x,y,z=symbols('x y z')
def main():
    folder=Path(__file__).parent
    words=list(reps())
    owner={}
    for i,w in enumerate(words):
        for p in perms:
            u=canonical_colors([w[k] for k in p])
            if u in owner:continue
            inverse=tuple(p.index(k) for k in range(10))
            owner[u]=(i,inverse)
    src=(folder.parent/'eisenstein'/'diameter_search.cpp').read_text()
    src=src.replace('found=true; cout<<"WITNESS "', 'cout<<"WITNESS "')
    with tempfile.TemporaryDirectory() as tmp:
        c=Path(tmp)/'s.cpp';c.write_text(src);exe=Path(tmp)/'s'
        subprocess.run(['g++','-O3','-std=c++20',str(c),'-o',str(exe)],check=True)
        out=subprocess.check_output([str(exe),'1','49','5','8'],text=True)
    record=[json.loads(v) for v in (folder/'screen_five_four.jsonl').read_text().splitlines()]
    polys={(r['class_id'],j):[Poly(v,x,y,z,domain=QQ) for v in c] for r in record for j,c in enumerate(r['retained_nonfinite_loci'])}
    def norm(v,w):a=v[0]-w[0];b=v[1]-w[1];return a*a+a*b+b*b
    counter=Counter();allshape=Counter();miss=0
    for line in out.splitlines():
        if not line.startswith('WITNESS '):continue
        P=[tuple(map(int,s.split(','))) for s in line.split()[3:]]
        for fs in combinations(P,5):
            ds=[norm(fs[i],fs[j]) for i,j in edges]
            if len(set(ds))!=4:continue
            w=canonical_colors(ds);i,ip=owner[w]
            labels=list(dict.fromkeys(ds[k] for k in ip));t=[F(a,labels[0]) for a in labels[1:]]
            assert canonical_colors([ds[k] for k in ip])==words[i]
            matched=False
            for k,p in polys.items():
                if k[0]!=i:continue
                if all(v.eval(dict(zip((x,y,z),t)))==0 for v in p):counter[k]+=1;matched=True
            if not matched:miss+=1
            allshape[i]+=1
    print(json.dumps({'observed_loci':[[i,j,n] for (i,j),n in sorted(counter.items())], 'all_five_subsets_classified':not miss,'witness_multiplicities':dict(sorted(allshape.items()))},sort_keys=True))
if __name__=='__main__':main()
