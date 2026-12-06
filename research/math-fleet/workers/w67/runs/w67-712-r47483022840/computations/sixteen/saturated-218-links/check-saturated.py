"""Compare both saturation extension programs to direct tetrahedron completion tests on small rosters."""
import itertools,json,subprocess,tempfile,hashlib
from pathlib import Path
R=Path(__file__).resolve().parent
def triples(n):return list(itertools.combinations(range(n),3))
def squares(n):return [list(itertools.combinations(q,3))for q in itertools.combinations(range(n),4)]
def H(n,w):return {e for e,b in zip(triples(n),w)if b=='1'}
def admissible(n,h):return all(any(e not in h for e in q)for q in squares(n))
def saturated(n,w):
 h=H(n,w);return all(not admissible(n,h|{e})for e in triples(n)if e not in h)
def labels(exe,n,t,seed):
 cmd=[str(R/exe),str(n),str(t)]
 cmd += [str(seed)] if exe in ('minimal-link','fast-link') else [str(2**64-1),str(seed),'-','-']
 p=subprocess.run(cmd,capture_output=True,check=True)
 return p.stdout.decode().splitlines()
def main():
 words=[''.join(s)for s in itertools.product('01',repeat=10)]
 words=[w for w in words if admissible(5,H(5,w))]
 result=[]
 with tempfile.TemporaryDirectory(dir=R) as d:
  seed=Path(d)/'parents'
  for t in (5,7,9,11,13,14):
   src=[w for w in words if 3*t<=6*w.count('1') and w.count('1')<=t]
   seed.write_text(''.join(w+'\n'for w in src))
   raw=labels('enumerate-stream',5,t,seed);sats=sorted(w for w in raw if saturated(6,w))
   a=sorted(labels('saturated',5,t,seed));b=sorted(labels('minimal-link',5,t,seed));c=sorted(labels('fast-link',5,t,seed));assert a==b==c==sats
   result.append({'old_order':5,'target':t,'parents':len(src),'ordinary':len(raw),'saturated':len(a)})
 print(json.dumps(result,indent=2))
if __name__=='__main__':main()
