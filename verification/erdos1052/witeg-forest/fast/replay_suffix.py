import json,hashlib,time,subprocess
from pathlib import Path
base=Path(__file__).resolve().parent; orig=base.parent
rows=json.loads((base/'expected.json').read_text())['rows'];assert len(rows)==922
out=base/'suffix';out.mkdir(exist_ok=True);dst=out/'rows.txt'
source={n:hashlib.sha256((base/n).read_bytes()).hexdigest() for n in ['FastOnly.lean','FastEquiv.lean','FinalForest.lean','NativeRow.lean','native/replay-native','expected.json']};(out/'bindings.json').write_text(json.dumps(source,indent=2)+'\n')
def expect(r):return [r['w'],r['visited'],r['lower'],r['upper'],0]
old=dst.read_text().splitlines() if dst.exists() else []
for k,l in enumerate(old):assert list(map(int,l.split()))==expect(rows[921-k]);
p=subprocess.Popen([str(base/'native'/'replay-native')],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);start=time.monotonic()
with dst.open('a',buffering=1) as f:
 for j in range(921-len(old),-1,-1):
  left=(orig/'native-922'/'rows.txt').read_text().splitlines()
  if j<len(left):break
  r=rows[j];mode=0 if r['group']==0 else 2
  print(r['w'],53,mode,file=p.stdin,flush=True);got=p.stdout.readline().strip();assert list(map(int,got.split()))==expect(r),(j,r,got,p.poll());print(got,file=f,flush=True)
  if (922-j)%25==0:print('suffix',922-j,'prefix',len(left),'gap',j-len(left),flush=True)
p.stdin.close();assert p.wait()==0
prefix=(orig/'native-922'/'rows.txt').read_text().splitlines();suffix=dst.read_text().splitlines();output=prefix+suffix[::-1][max(0,len(prefix)+len(suffix)-922):];assert len(output)==922
for r,l in zip(rows,output):assert list(map(int,l.split()))==expect(r)
combined=out/'combined.txt';combined.write_text('\n'.join(output)+'\n');receipt={'verified_rows':len(rows),'visited':sum(r['visited'] for r in rows),'lower':sum(r['lower'] for r in rows),'upper':sum(r['upper'] for r in rows),'unresolved':0,'ordinary_compiler_binary_rows':len(prefix),'kernel_equivalent_scanner_binary_rows':len(suffix),'inputs':source,'ordinary_build_bindings':json.loads((orig/'native-922/bindings.json').read_text()),'combined_rows_sha256':hashlib.sha256(combined.read_bytes()).hexdigest(),'seconds':time.monotonic()-start,'scope':'Native evaluation of stock Lean compiler output with kernel-verified equivalence of the optimized candidate enumerator. This is not a kernel evaluation of the entire forest.'};(out/'complete.json').write_text(json.dumps(receipt,indent=2)+'\n');print(receipt,flush=True)
