import json,math,pathlib,subprocess,tempfile
P=pathlib.Path(__file__).resolve().parent
def run(args,w):subprocess.run(list(map(str,args)),cwd=w,check=True)
def main():
 cert=json.loads((P/'seven-prime-certificate.json').read_text())
 with tempfile.TemporaryDirectory() as wd:
  w=pathlib.Path(wd)
  for name,src in [('generate',P.parent/'smooth-unit-source.cpp'),('local',P/'local-six-fast.cpp')]:
   run(['c++','-O3','-std=c++17',src,'-o',w/name],w)
  for n in (6,7):
   data=cert[str(n)];abc=f'unit-abc-{n}.tsv';run([w/'generate',n,10**12,abc],w)
   rows={tuple(map(int,l.split())) for l in (w/abc).read_text().splitlines()};assert len(rows)=={6:545,7:1433}[n]
   for a,b in rows:
    assert 0<a<=b and math.gcd(a,b)==1
    v=a*b*(a+b)
    for p in [2,3,5,7,11,13,17][:n]:
     while v%p==0:v//=p
    assert v==1
   run(['python3',P/'first-pairs.py',n],w);run(['python3',P/'local-blocks.py',n],w)
   run([w/'local',f'unit-six-blocks-{n}.txt','frontier.txt'],w);actual=[]
   for l in (w/'frontier.txt').read_text().splitlines():
    v=list(map(int,l.split()));A,B,g=v[:3];actual.append([A,B,v[3::2],v[4::2],g])
   assert actual==data['frontier']
   (w/'triples.json').write_text(json.dumps(data['cover']));out=[]
   for i in range(len(data['cover'])):
    proc=subprocess.run(['node','--max-old-space-size=160',str(P/'triple-fields.mjs'),'triples.json',str(i)],cwd=w,text=True,stdout=subprocess.PIPE,check=True)
    out+=json.loads(proc.stdout)
   assert out==data['results'];seen=set();tally={}
   for (tr,covered),r in zip(data['cover'],out):
    assert not r.get('error')
    for j in covered:
     assert j not in seen;seen.add(j)
     A,B,hh,dd,g=data['frontier'][j]
     assert all(any(hh[k]//g==h and dd[k]==d for k in range(6)) for h,d in tr)
     ans=[]
     for c in map(int,r['solutions']):
      if all((1+c*(h//g))%d==0 and math.isqrt((1+c*(h//g))//d)**2*d==1+c*(h//g) for h,d in zip(hh,dd)):ans.append(c)
     for c in ans:assert c in (g*A,g*B)
     label='first' if ans==[g*A] else 'second' if ans==[g*B] else 'empty'
     assert len(ans)<=1;tally[label]=tally.get(label,0)+1
   assert len(seen)==len(actual) and tally==data['conclusion']['counts']
 print('All six-prime and seven-prime potential sextuples excluded.')
if __name__=='__main__':main()
