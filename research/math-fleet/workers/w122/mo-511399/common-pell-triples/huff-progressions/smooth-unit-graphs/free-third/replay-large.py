import json,pathlib,subprocess,tempfile,math
P=pathlib.Path(__file__).resolve().parent
def run(args,w):subprocess.run(list(map(str,args)),cwd=w,check=True)
def main():
 cert=json.loads((P/'large-prime-certificate.json').read_text())
 with tempfile.TemporaryDirectory() as wd:
  w=pathlib.Path(wd)
  for name,src in [('generate',P.parent/'smooth-unit-source.cpp'),('local',P/'local-six-fast.cpp')]:run(['c++','-O3','-std=c++17',src,'-o',w/name],w)
  for ns,data in cert.items():
   n=int(ns);abc=f'unit-abc-{n}.tsv';run([w/'generate',n,10**12,abc],w)
   rows={tuple(map(int,l.split())) for l in (w/abc).read_text().splitlines()};assert len(rows)==data['abc_count']
   for a,b in rows:
    assert 0<a<=b and math.gcd(a,b)==1
    u=a*b*(a+b)
    for p in data['primes']:
     while u%p==0:u//=p
    assert u==1
   run(['python3',P/'first-pairs.py',n],w);run(['python3',P/'local-blocks.py',n],w)
   run([w/'local',f'unit-six-blocks-{n}.txt','frontier.txt'],w)
   source=[]
   for l in (w/'frontier.txt').read_text().splitlines():
    v=list(map(int,l.split()));a,b,g=v[:3];source.append([a,b,v[3::2],v[4::2],g])
   assert len(source)==data['frontier_count']
   (w/f'unit-six-residual-{n}.json').write_text(json.dumps({'survivors':source}))
   run(['python3',P/'cover.py',n],w);cover=json.loads((w/f'unit-triple-cover-{n}.json').read_text())
   assert [t for t,idx in cover]==data['triples']
   out=[];(w/'triples.json').write_text(json.dumps(cover))
   for i in range(len(cover)):
    pr=subprocess.run(['node','--max-old-space-size=160',str(P/'triple-fields.mjs'),'triples.json',str(i)],cwd=w,text=True,stdout=subprocess.PIPE,check=True)
    out+=json.loads(pr.stdout)
   assert out==data['results'];seen=set();counts={}
   for (t,ids),r in zip(cover,out):
    assert not r.get('error')
    for j in ids:
     assert j not in seen;seen.add(j);a,b,H,D,g=source[j]
     assert all(any(H[k]//g==h and D[k]==d for k in range(6)) for h,d in t)
     xs=[]
     for c in map(int,r['solutions']):
      if all((1+c*(h//g))%d==0 and math.isqrt((1+c*(h//g))//d)**2*d==1+c*(h//g) for h,d in zip(H,D)):xs.append(c)
     assert len(xs)<=1 and all(c in (a*g,b*g) for c in xs)
     key='empty' if not xs else 'first' if xs[0]==a*g else 'second';counts[key]=counts.get(key,0)+1
   assert len(seen)==len(source) and counts==data['counts']
 print('Every stored prime alphabet is completely closed.')
if __name__=='__main__':main()
