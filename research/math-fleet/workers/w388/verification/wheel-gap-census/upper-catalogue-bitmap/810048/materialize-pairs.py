"""Recover an actual prime-class witness from a recorded disjoint-pair assignment."""
import json, hashlib, math,sys
from pathlib import Path
d=Path(__file__).parent
old=json.loads((d/'gap-769552.json').read_bytes());ranks=json.loads((d/sys.argv[1]).read_bytes());j=ranks['rows'][-1]
h=old['gap']-1;r=j['r'];z=j['q'];B=ranks['B']
prime=bytearray(b'\1')*(z+1);prime[:2]=b'\0\0'
for p in range(2,math.isqrt(z)+1):
 if prime[p]:prime[p*p::p]=bytes(len(prime[p*p::p]))
pr=[i for i,v in enumerate(prime)if v];oldps=pr[:old['prime_count']];newps=pr[len(oldps):];assert len(newps)==r
arms=[]
for sign,zero in [(-1,0),(1,h+1)]:
 hit=bytearray(B+1)
 for p,b in zip(oldps,old['residues']):
  t=sign*(b-zero)%p;hit[t::p]=bytes([1])*len(hit[t::p])
 arms.append([v for v,b in enumerate(hit) if not b])
l,rr=arms;i=j['left'];k=j['right'];s=-l[i];gap=old['gap']+l[i]+rr[k];assert j['width']+1==gap
remain={-v for v in l[:i]}|{h+1+v for v in rr[:k]};match={}
for q,a,b in j['matching']:
 u=-l[a];v=h+1+rr[b];assert q not in match and q in newps and u%q==v%q and a<i and b<k
 remain.remove(u);remain.remove(v);match[q]=u%q
free=[p for p in newps if p not in match];assert len(free)==len(remain)
for q,u in zip(free,sorted(remain)):match[q]=u%q
res=[(a-s)%p for p,a in zip(pr,old['residues']+[match[p]for p in newps])]
check=bytearray(gap+1)
for p,b in zip(pr,res):check[b::p]=bytes([1])*len(check[b::p])
assert not check[0] and not check[-1] and all(check[1:-1])
data=dict(prime_count=len(pr),last_prime=z,gap=gap,residues=res)
out=d/f'gap-{gap}-at-{z}.json';out.write_text(json.dumps(data,separators=(',',':'))+'\n');print(out,hashlib.sha256(out.read_bytes()).hexdigest(),len(remain),len(match))
