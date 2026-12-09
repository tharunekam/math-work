from pathlib import Path
import hashlib, re, json
import sys
source=Path(sys.argv[1]);target=Path(sys.argv[2]);s=source.read_text();assert hashlib.sha256(s.encode()).hexdigest()=='0114c7ad89c796bad4c1766962673fdde9ead373bd83d628aebb557b87399703';pat=re.compile(r'(def (?:pat|clip)([0-9]+) : BasisPattern := ⟨([0-9]+),(0x[0-9a-f]+),([0-9]+),\n  )\((0x[0-9a-f]+) \* \(\(2\^([0-9]+)-1\) / \(2\^([0-9]+)-1\)\)\) % 2\^([0-9]+)⟩')
stride=8952879122460;cases=[]
def translate(m):
 _,n,q,mask,inv,one,K,q2,bits=m.groups();n,q,inv,K,q2,bits=map(int,(n,q,inv,K,q2,bits));one=int(one,16);mask=int(mask,16);assert n==q==q2 and (stride*inv)%q==1 and K%q==0
 value=one*((2**K-1)//(2**q-1))%(2**bits)
 raw=0
 for i in range(bits):
  if mask>>(stride*i%q)&1:raw|=1<<i
 assert raw==value
 cases.append((q,K,bits));return m.group(1)+hex(value)+'⟩'
out,changed=pat.subn(translate,s);assert changed==74
f=target;f.write_text(out)
res={'patterns':changed,'independentlyCheckedBits':sum(b for _,_,b in cases),'width':11170,'maxBasisBits':max(b for _,_,b in cases),'bytes':f.stat().st_size,'sha256':hashlib.sha256(f.read_bytes()).hexdigest(),'originalSHA256':hashlib.sha256(s.encode()).hexdigest(),'siteLimit':524288}
assert res['bytes']<=res['siteLimit'];print(json.dumps(res))
