import json,pathlib,subprocess,tempfile
P=pathlib.Path(__file__).resolve().parent
def run(args,w):subprocess.run(list(map(str,args)),cwd=w,check=True)
def main():
 cert=json.loads((P/'five-prime-certificate.json').read_text())
 with tempfile.TemporaryDirectory() as work:
  w=pathlib.Path(work)
  run(['c++','-O3','-std=c++17',P.parent/'smooth-unit-source.cpp','-o',w/'generate'],w)
  for n,ns in [(4,1933),(5,112364)]:
   path=f'unit-abc-{n}.tsv';run([w/'generate',n,10**12,path],w)
   rows={tuple(map(int,l.split())) for l in (w/path).read_text().splitlines()}
   assert len(rows)=={4:63,5:190}[n]
   for a,b in rows:
    import math
    assert 0<a<=b and math.gcd(a,b)==1
    m=a*b*(a+b)
    for p in [2,3,5,7,11][:n]:
     while m%p==0:m//=p
    assert m==1
   run(['python3',P/'first-pairs.py',n],w)
   run(['python3',P/'local-six.py',n],w)
   local=json.loads((w/f'unit-mod-six-{n}.json').read_text());assert local['total']==ns
   if n==4:assert local['survivors']==[]
   else:assert local['survivors']==cert['verified_frontier'] and local['excluded']==cert['eliminated_locally']
  actual=[]
  for i in range(64):
   proc=subprocess.run(['node','--max-old-space-size=120',str(P/'six-field.mjs'),'unit-mod-six-5.json',str(i),str(i+1)],cwd=w,text=True,stdout=subprocess.PIPE,check=True)
   actual.extend(json.loads(line) for line in proc.stdout.splitlines())
  assert actual==cert['field_checks'] and len(actual)==64
  for (a,b,hs,ds,g),r in zip(cert['verified_frontier'],actual):assert r['solutions']==[str(g*a)]
 print('All 112364 six-subsets closed; 64 complete norm-orbit certificates reproduced.')
if __name__=='__main__':main()
