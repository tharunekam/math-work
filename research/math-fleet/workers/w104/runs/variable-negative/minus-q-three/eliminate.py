from pathlib import Path
from ast import literal_eval
from collections import defaultdict
P=Path(__file__).resolve().parent
E=literal_eval((P/'E.txt').read_text());F=literal_eval((P/'P.txt').read_text())
def det():
    cache={0:1}
    for f,i in [(E,i) for i in range(8)]+[(F,i) for i in range(6)]:
        nxt={}
        for mask,p in cache.items():
            if not p:continue
            for x,z,a in f:
                bit=1<<(z+i)
                if not mask&bit:
                    y=mask|bit
                    nxt[y]=nxt.get(y,0)^(p<<(x+128*a))
        cache=nxt
    p=cache[(1<<14)-1]
    cols=defaultdict(int)
    while p:
        i=(p&-p).bit_length()-1;p^=1<<i
        cols[i//128]^=1<<(i%128)
    return cols
def divmod2(p,q):
    k=0
    while p.bit_length()>=q.bit_length():
        s=p.bit_length()-q.bit_length();k^=1<<s;p^=q<<s
    return k,p
def compute():
    f=det();g=0
    for p in f.values():
        while p:g,p=p,divmod2(g,p)[1]
    terms=[]
    for a,p in f.items():
        q,r=divmod2(p,g);assert r==0
        while q:
            x=(q&-q).bit_length()-1;q^=1<<x;terms.append((x,a))
    return g,sorted(terms)
if __name__=='__main__':
    g,terms=compute();print(hex(g),len(terms),max(x for x,a in terms),max(a for x,a in terms))
    (P/'terms.inc').write_text(',\n'.join('{%d,%d}'%t for t in terms)+'\n')
    (P/'equations.inc').write_text('const int e_terms[][3]={'+','.join('{%d,%d,%d}'%tuple(v) for v in E)+'};\nconst int p_terms[][3]={'+','.join('{%d,%d,%d}'%tuple(v) for v in F)+'};\n')
