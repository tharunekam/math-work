"""Re-encode complete 128-cell Lean Nat arrays as small arithmetic blocks for kernel lookup."""
import argparse,re,json,hashlib
from pathlib import Path
import sys
sys.path.insert(0,str(Path('verification/w138-e107-solver').resolve()))
from assemble import numeral_table
PFX=('lA','lD','learn')
def encode(xs,n):
 xs=list(xs)+[0]*(n-len(xs));w=max(v.bit_length() for v in xs)
 f=sum(v<<(w*i) for i,v in enumerate(xs))
 fixed=(f<<15)|(w<<1)
 offsets=[];at=0;vdata=0
 for v in xs:
  vdata|=v<<at;at+=v.bit_length();offsets.append(at)
 b=max(1,at.bit_length());offdata=sum(v<<(b*i) for i,v in enumerate(offsets))
 varied=((((vdata<<(n*b))|offdata)<<15)|(b<<1)|1)
 assert w<16384 and b<16384
 return min((fixed,varied),key=lambda z:z.bit_length())
def decode(code,n,i):
 w=(code>>1)%16384;raw=code>>15
 if code%2==0:return (raw>>(w*i))% (1<<w)
 lo=0 if i==0 else (raw>>(w*(i-1))) % (1<<w)
 hi=(raw>>(w*i)) % (1<<w)
 return (raw>>(n*w+lo))%(1<<(hi-lo))
dec='''def fastValue (c n i : Nat) : Nat :=
  let w := (c >>> 1) % 16384
  let x := c >>> 15
  if c%2=0 then (x >>> (w*i)) % 2^w else
  let lo := if i=0 then 0 else (x >>> (w*(i-1))) % 2^w
  let hi := (x >>> (w*i)) % 2^w
  (x >>> (n*w+lo)) % 2^(hi-lo)
'''
def replace(source,n,pg):
 original=source;meta={}
 for base in PFX:
  rx=re.compile(r'(?m)^def '+base+r'(\d+) : Array Nat := #\[([^\n]*)\]\n')
  matches=list(rx.finditer(source))
  assert matches and [int(m[1]) for m in matches]==list(range(len(matches)))
  vals=[[int(v.strip(),0) for v in m[2].split(',')] for m in matches]
  arr=[v for xs in vals for v in xs]
  assert all(len(x)==128 for x in vals[:-1])
  slots=(len(matches)*128);full=arr+[0]*(slots-len(arr))
  codes=[encode(full[k:k+n],n) for k in range(0,slots,n)]
  assert all(decode(codes[i//n],n,i%n)==v for i,v in enumerate(full))
  name='w'+base
  table=numeral_table(name,codes,pg)
  t=f'def {base}Read (i : Nat) : Nat :=\n  let k := min (i / 128) {len(matches)-1} * 128 + i % 128\n  fastValue ({name}Read (k/{n})) {n} (k%{n})\n'
  block=table+t
  read=re.search(r'(?m)^def '+base+r'Read [^\n]+\n',source)
  source=source[:matches[0].start()]+(dec if base==PFX[0] else '')+block+source[read.end():]
  meta[base]=dict(cells=len(arr),original_pages=len(matches),nats=len(codes),fixed=sum(c%2==0 for c in codes),bits=max(c.bit_length() for c in codes))
 return source,dict(block=n,index_array=pg,cells=meta,original=len(original.encode()),bytes=len(source.encode()),sha256=hashlib.sha256(source.encode()).hexdigest())
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);p.add_argument('--n',type=int);p.add_argument('--page',type=int);a=p.parse_args()
 best=None;rows=[]
 for n in ([a.n] if a.n else [4,8,16,32,64]):
  for pg in ([a.page] if a.page else [4,8,16]):
   t,d=replace(a.source.read_text(),n,pg);rows.append(d)
   if best is None or d['bytes']<best[0]:best=(d['bytes'],t,d)
 a.out.write_text(best[1]);a.out.with_suffix('.tables.json').write_text(json.dumps({'best':best[2],'candidates':rows},indent=2)+'\n')
 print([(r['block'],r['index_array'],r['bytes']) for r in rows],flush=True)
