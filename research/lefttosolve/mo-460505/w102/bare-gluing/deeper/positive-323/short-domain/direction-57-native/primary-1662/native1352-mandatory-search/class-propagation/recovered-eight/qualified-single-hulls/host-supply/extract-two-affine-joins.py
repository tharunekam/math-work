"""Produce elementary short/short obstructions using at most three ordinary affine line completions."""
from pathlib import Path
import argparse,base64,collections,hashlib,json,struct,zlib
N=2187
def decode(s):return zlib.decompress(base64.b64decode(s))
def read(p):return json.loads(p.read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def numbers(b):
 n=q=0
 for v in b:
  n+=(v&127)<<q
  if v>=128:q+=7
  else:yield n;n=q=0
 assert not q
def plus(x,y):return sum(p*((x//p+y//p)%3) for p in (1,3,9,27,81,243,729))
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('bare',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 data=read(a.bare/'manifest.json');F=(a.bare/'bare.u8').read_bytes();assert sha(F)==data['bare_flags_sha256']
 gains={int(k):[i for i,s in r['new_positives']] for k,r in json.loads(decode(read(a.bare/'bare-positive-sites.json')['trace_json_zlib_base64'])).items()}
 op=[plus(d,d) for d in range(N)]
 oldpos={};pairs={};exterior_used=set()
 for name,expected in data['proof_shards']:
  f=a.bare/name;assert sha(f.read_bytes())==expected;j=read(f);b=decode(j['packed_zlib_base64']);assert sha(b)==j['raw_sha256'];it=iter(numbers(b))
  for k in it:
   n=next(it);q=0;extra=gains[k];s=k//N
   for _ in range(n):
    q+=next(it);idx,pidx=divmod(next(it),27)
    if q%N:continue
    t=q//N;v=extra[idx];m,x=divmod(v,N)
    if m not in oldpos:oldpos[m]=[p for p in range(N) if F[m*N+p]==1]
    allowed=sorted(set(oldpos[m])|{i%N for i in extra if i//N==m});y=allowed[pidx];z=op[plus(x,y)]
    assert F[m*N+z]==2 and min(plus(x,op[y]),plus(y,op[x]))==t
    seeds=[];joins=[];ok=True
    for u in (x,y):
     if F[m*N+u]==1:seeds.append(u)
     else:
      v,w=plus(u,s),plus(u,op[s])
      if F[m*N+v]!=1 or F[m*N+w]!=1:ok=False;break
      seeds.extend((v,w));joins.append([v,w,s,0,u])
    if not ok:continue
    joins.append([x,y,t,0,z]);ss=tuple(sorted((s,t)));r=dict(sh=ss,mark=m,seeds=sorted(set(seeds)),joins=joins,exterior=z)
    old=pairs.get(ss)
    if old is None or (len(joins),m,seeds)<(len(old['joins']),old['mark'],old['seeds']):pairs[ss]=r
 out=dict(scope='Bare specimen 323; each pair cannot be simultaneously short. Only displayed original physical interior/exterior flags are used.',bare_flags_sha256=sha(F),original_short_pairs=len(pairs),frequency=dict(collections.Counter(len(r['joins']) for r in pairs.values())),proofs=[pairs[k] for k in sorted(pairs)])
 a.out.write_text(json.dumps(out,separators=(',',':'))+'\n');print(len(pairs),out['frequency']);print(out['proofs'][:2])
if __name__=='__main__':main()
