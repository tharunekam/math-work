from pathlib import Path
import json, math, hashlib, sys
sys.set_int_max_str_digits(12000)
base=Path(__file__).resolve().parents[3]
load=lambda n:json.loads((base/n).read_bytes())
old=load('rank-five-20-spare/extended-pool.json')
prior=set(load('rank-five-21-regular/complete.json')['pool'])|set(old['newMarks'])
names={q for f in (base/'rank-five-19-boundaries/tight').glob('range*.json') for *_,ns,forms in json.loads(f.read_bytes()) for q in ns}
extra=sorted(map(int,names-prior));D=math.prod(map(int,prior|names));E=math.prod(extra)**20
A=(13313**64+1)//2;B=(39937**64+1)//2;C=(2**3328+1)//((2**256+1)*13313*39937)
assert len(prior)==629 and len(extra)==268 and max(extra)<2**64
assert min(extra)**21>max(A+1,B+1)
def digest(n):return hashlib.sha256(n.to_bytes((n.bit_length()+7)//8,'big')).hexdigest()
meta=dict(old=629,extra=[str(q) for q in extra],total=len(prior|names),maxPoolPrime=str(max(map(int,prior|names))),poolBits=D.bit_length(),fixedLiftBits=E.bit_length(),common={k:str(math.gcd(D,m)) for k,m in [('A',A),('B',B),('C',C)]},variables=[])
for b,s0 in [(1238926361552897,3),(93461639715357977769163558199606896584051237541638188580280321,9)]:
 u=pow(b,2**64,D); g=math.gcd(D,u-1);h=[]
 for s in range(s0,100):
  K=(b**(2**s)+3)//4
  if K>D:h.append(dict(s=s,oversize=True,bits=K.bit_length()));break
  t=math.gcd(D,K);assert K//t>1
  h.append(dict(s=s,poolGcd=str(t),outsideBits=(K//t).bit_length(),outsideSHA256=digest(K//t)))
 meta['variables'].append(dict(base=str(b),terminal=str(g),terminalResidueSHA256=digest(u),small=h))
z=Path(__file__).resolve().parent/'results';z.mkdir(exist_ok=True)
(z/'pool-bound.json').write_text(json.dumps(meta,indent=2)+'\n')
with (z/'lift-inputs.txt').open('w') as f:
 for group,n in zip(old['fixed'],[A,B]):print(n,group['result'],math.prod(extra),20,file=f)
