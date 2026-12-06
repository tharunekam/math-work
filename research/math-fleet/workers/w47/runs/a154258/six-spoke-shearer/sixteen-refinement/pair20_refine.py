from rank15 import *
from pathlib import Path
assert Path('pairs20_fib.txt').read_bytes()==Path('pairs20_luc.txt').read_bytes()
rows=[]; seen=set()
for line in open('pairs20_fib.txt'):
 mask,m,J,tests,B,bit,cap,nh,*hits=map(int,line.split()); S=tuple(q for i,q in enumerate(V) if mask>>i&1); U=frozenset(S); h=2*m*prod(S); i=int(m==3)
 assert len(S)==2 and m in (1,3) and J==20000000 and (U,m) not in seen; seen.add((U,m))
 assert len(hits)==nh and hits==sorted(set(hits)) and all(h<p<=h*J+1 and p%h==1 and p%5 in (1,4) for p in hits)
 n=primitive(S,1)
 if m==3: n,r=divmod(primitive(S,3),n);assert not r
 valid=[p for p in hits if n%p==0]; tail=h*(J+1)+1; z=prod(valid); assert z<=n
 k=0
 while z*tail<=n:z*=tail;k+=1
 old=R[U][i]; new=min(old,len(valid)+k); a=list(R[U]);a[i]=new;R[U]=tuple(a)
 rows.append(dict(S=S,m=m,tests=tests,valid=valid,old=old,new=new,tail=tail,bits=n.bit_length()))
assert len(seen)==56
if __name__=='__main__':
 print('pair screen tests',sum(x['tests'] for x in rows),'improved',sum(x['new']<x['old'] for x in rows)); print([(x['S'],x['m'],x['old'],x['new']) for x in rows if x['new']<x['old']]); Path('pair20_caps.json').write_text(json.dumps(rows,sort_keys=True,indent=2)+'\n')
