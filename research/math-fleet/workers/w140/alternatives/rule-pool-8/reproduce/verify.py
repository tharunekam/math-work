"""Decode the actual generated Lean literals and derive a conventional LRAT for an independent verifier."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import gzip
import io
import json
from pathlib import Path
import re
import subprocess

from inputs import array, chunks, original

def learned_rows(s,count):
 starts=array(s,'literalStarts');stops=array(s,'literalStops');offs=array(s,'literalOffsets');tree=array(s,'literalDivides')
 ch=int(re.search(r'rank / (\d+)\)',s[s.index('def literalLeaf'):])[1])
 syms=chunks(s,'litSymbol',offs[-1]+(stops[-1]-starts[-1]+ch-1)//ch,32);leaves={}
 for d,low in enumerate(starts):
  for r in range(stops[d]-low):
   w=syms[offs[d]+r//ch];k=w%16;x=w>>4;previous=-1
   for i in range(r%ch+1):
    y=x>>k;z=(y&-y).bit_length()-1;y>>=z+1
    previous+=1+((2**z+y%(2**z)-1)<<k)+x%(2**k);x=y>>z
   leaves[d,low+r]=previous
 def read(d,c,m,x):
  if not m:return [],x
  if (d,c) in leaves:
   if m!=1:raise ValueError('impossible terminal population')
   return [leaves[d,c]],x
  t=tree[m];pos=0
  while True:
   node=(t>>(8*pos))%256
   if node>=128: left=node-128;break
   pos+=1+node*(x%2);x>>=1
  a,x=read(d+1,c*2,left,x);b,x=read(d+1,c*2+1,m-left,x)
  return a+b,x
 ans=[]
 for w in chunks(s,'litCode',count,32):
  r,x=read(0,0,w%64,w>>6)
  if x!=1:raise ValueError('nonterminal literal data')
  ans.append(r)
 return ans

def rule_rows(src,total,b,cnf):
 binom=array(src,'binomials'); pp=array(src,'packedPair');starts=array(src,'pairStarts');units=array(src,'ruleUnits');dense=array(src,'denseGroups');of=array(src,'baseOff')
 pg=int(re.search(r'baseMaskRead \(i / (\d+)\)',src)[1]);bm=chunks(src,'baseMask',(b+pg-1)//pg,64)
 choose=lambda n,k:binom[7*n+k]
 def unrank(n,low,k,r):
  out=[]
  for cnt in range(n-1,-1,-1):
   if not k:break
   z=choose(cnt,k-1)
   if r<z:out.append(low);k-=1
   else:r-=z
   low+=1
  if r or k:raise ValueError('invalid subset')
  return out
 def original_col(a,b,c):return 1+560-choose(16-a,3)+(choose(15-a,2)-choose(16-b,2))+(c-b-1)
 def ax(t,a,b):return 1+560+120*(t-1)+(120-choose(16-a,2))+(b-a-1)
 def row(j):
  if j<14560:
   a,b,c,d=unrank(16,0,4,j//8);m=[original_col(a,b,c),original_col(a,b,d),original_col(a,c,d),original_col(b,c,d)];p=(j//2)%4
   x,y,z=[m[n] for n in ((0,1,2),(0,1,3),(0,2,3),(1,2,3))[p]];s=1 if j%2==0 else -1;return [s*x,-s*y,s*z]
  if j<18928:
   a,b,c,d,e=unrank(16,0,5,j-14560);return [-original_col(a,b,c),-original_col(b,c,d),-original_col(c,d,e)]
  if j<26936:
   a,b,c,d,e,f=unrank(16,0,6,j-18928);return [original_col(a,b,c),original_col(b,c,d),original_col(c,d,e),original_col(d,e,f)]
  if j>=35744:
   u=units[j-35744];return [original_col(u%16,(u>>4)%16,(u>>8)%16)*(1 if u>=4096 else -1)]
  lo,hi=0,120
  for _ in range(8):
   if hi<=lo+1:break
   m=(lo+hi)//2
   if starts[m]<=j:lo=m
   else:hi=m
  a,b=pp[lo]%16,pp[lo]//16;t=j-starts[lo];n=b-a-1
  if t==0:return [-ax(3,a,b),-ax(2,a,b)]
  if t==1:return [-ax(1,a,b),-ax(4,a,b)]
  if t<2+n:return [-original_col(a,a+1+(t-2),b),ax(1,a,b)]
  q=t-2-n;cut=2*choose(n,2)
  if q<cut:
   x,y=unrank(n,a+1,2,q//2);s=-1 if q%2==0 else 1
   return [s*original_col(a,x,y),s*original_col(x,y,b),ax(3 if q%2==0 else 2,a,b)]
  x,y,z=unrank(n,a+1,3,q-cut);return [original_col(a,x,y),original_col(x,y,z),original_col(y,z,b),ax(4,a,b)]
 full=[list(map(int,l.split()[:-1])) for l in cnf.read_text().splitlines()[1:]]
 if any(row(j)!=c for j,c in enumerate(full)):raise ValueError('original universe reconstruction failed')
 rs=[]
 for i in range(b):
  mask=bm[i//pg]
  for _ in range(i%pg):mask&=mask-1
  sel=of[i//pg]+(mask&-mask).bit_length()-1
  rs.append([2*((dense[(abs(v)-1)//32]>>(10*((abs(v)-1)%32)))%1024)+(v>0) for v in row(sel)])
 return rs+learned_rows(src,total-b)

def decode_pools(source,count):
    group = int(re.search(r'poolValues \(off / (\d+)\)',source)[1])
    if group != 8: raise ValueError('Unexpected subgroup')
    pools = []
    for word in chunks(source,'cache',(count+group-1)//group,32):
        width=word%16
        x=word>>4
        off=0
        row=[]
        while x>1:
            rem=x%(1<<width)
            y=x>>width
            if y==0: raise ValueError('Invalid gap code')
            z=(y&-y).bit_length()-1
            y>>=z+1
            item=off+((2**z+y%(2**z)-1)<<width)+rem
            row.append(item)
            off=item+1
            x=y>>z
        if x!=1: raise ValueError('Missing pool terminator')
        pools.append(row)
    return pools


def replay(args):
    src=args.source.read_bytes()
    cnf=args.cnf.read_bytes()
    if sha256(src).hexdigest()!='b3b073796322ef00f9318a100e95cfe28209018cee61a3c1894e25813b377dc7':
        raise ValueError('Unexpected standalone source digest')
    if sha256(cnf).hexdigest()!='d1939135d1676b9ff8f9244835f07ae21abd5bba9b851310dc0846d5adc47ffb':
        raise ValueError('Unexpected CNF digest')
    tracehash=sha256(gzip.decompress(args.trace.read_bytes())).hexdigest()
    if tracehash!='40a73c12b2810015ce5662f74ae5eac5f59c4a562e7c219d2c676becbd667987':
        raise ValueError('Unexpected original trace digest')
    ids, original_clauses, expected, b=original(args.cnf,args.trace)
    s=src.decode()
    rows=rule_rows(s,len(ids),b,args.cnf)
    if rows[:b]!=expected[:b] or any(sorted(x)!=sorted(y) for x,y in zip(rows[b:],expected[b:])):
        raise ValueError('Reconstructed clause differs from its reference')
    pools=decode_pools(s,len(ids)-b)
    masks=[sum(1<<v for v in set(row)) for row in rows]
    work=0
    stages=Counter()
    references=0
    with io.StringIO() as out:
        for pos in range(len(ids)-b):
            i=b+pos
            m=masks[i]
            used=[]
            options=[(j,masks[j]) for j in pools[pos//8] if j<i]
            for sweep in range(1,81):
                initial=m
                for j,c in options:
                    work+=1
                    available=c-(c&m)
                    if available==0:
                        used.append(j)
                        break
                    if available & (available-1) == 0:
                        new=1<<((available.bit_length()-1)^1)
                        if not m&new:
                            m|=new
                            used.append(j)
                else:
                    if initial==m: raise ValueError(f'Propagation stalled on row {i}')
                    continue
                break
            else: raise ValueError(f'Propagation exceeded its depth on row {i}')
            references+=len(used)
            stages[sweep]+=1
            print(ids[i],*original_clauses[i],0,*(ids[j] for j in used),0,file=out)
        recovered=out.getvalue().encode()
    digest=sha256(recovered).hexdigest()
    if digest!='6ddcc2b82dd092cd7f38f3bc0bc8a562d714b178eaac771f078147dd15aad42b':
        raise ValueError('Unexpected reconstructed LRAT digest')
    checked=subprocess.run([str(args.lrat_check),str(args.cnf),'/dev/stdin'],input=recovered,capture_output=True,check=True)
    log=checked.stdout.decode()
    if 'c VERIFIED' not in log.splitlines():
        raise ValueError('C checker did not confirm the empty clause')
    print(json.dumps({'source_sha256':sha256(src).hexdigest(),'source_bytes':len(src),
        'cnf_sha256':sha256(cnf).hexdigest(),'original_lrat_sha256':tracehash,
        'recovered_lrat_sha256':digest,'learned':len(ids)-b,'inputs':b,'passes':dict(sorted(stages.items())),
        'candidate_checks':work,'hint_references':references,'checker_sha256':sha256(args.lrat_check.read_bytes()).hexdigest(),
        'checker_exit':checked.returncode,'checker_stdout':log},indent=2))


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for name in ['source','cnf','trace','lrat_check']:p.add_argument(name,type=Path)
    replay(p.parse_args())
