"""Read the immutable CNF and trimmed positive-RUP reference."""
from pathlib import Path
import gzip
import re

def original(cnf, certificate):
    clauses = [tuple(map(int,line.split()[:-1])) for line in cnf.read_text().splitlines() if line and line[0] not in 'cp']
    learned=[]
    with gzip.open(certificate,'rt') as inp:
        for l in inp:
            a=list(map(int,l.split())); z=a.index(0,1)
            learned.append((a[0],tuple(a[1:z]),a[z+1:-1]))
    base=sorted({j for _,_,hs in learned for j in hs if j<=len(clauses)})
    ids=base+[i for i,_,_ in learned]
    cs=[clauses[j-1] for j in base]+[c for _,c,_ in learned]
    dense={v:i for i,v in enumerate(sorted({abs(x) for c in cs for x in c}))}
    return ids,cs,[[2*dense[abs(x)]+int(x>0) for x in c] for c in cs],len(base)


def array(src, name):
    match = re.search(r'(?m)^def '+re.escape(name)+r' : Array Nat := #\[([^\n]*)\]$', src)
    if match is None: raise ValueError('missing '+name)
    return [int(x,0) for x in match[1].split(',') if x]


def chunks(src, name, n, step):
    out=[]
    for i in range((n+step-1)//step): out.extend(array(src,name+str(i)))
    if len(out)!=n: raise ValueError('wrong array length for '+name)
    return out
