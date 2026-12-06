"""Combine the 218 explicit local rows with a checked finite forest for the two zero-three cases."""
import hashlib,json,re,sys
from pathlib import Path
root,base,output=map(Path,sys.argv[1:4])
j=json.loads((root/'joint-table.json').read_text());t=(root/'closed_rows.lean.inc').read_text()
templates=base.read_text();origblob=hashlib.sha1(b'blob 189035\0'+templates.encode()).hexdigest()
assert origblob=='6566716161425630603e5ebdc503c64c0fae24d2'
templates=templates.replace('haveI : Decidable (P k j U) := d k j U','letI : Decidable (P k j U) := d k j U')
n=len(j['rows']) if len(sys.argv)==4 else min(len(j['rows']),int(sys.argv[4]))
windows=[];prev='beginRows'
# Each literal is checked separately; the typed block boundaries keep inferred indices small.
for start in range(0,n,12):
    stop=min(start+12,n)
    name='rows'+str(stop)
    term=prev
    for i in range(start,stop):
        term=f'row ({term}) (by decide +kernel)'
    windows.append(f'have {name} : ∀ i<{stop}, ok i :=\n      {term}')
    prev=name
for k,v in [('RECORDS',',\n      '.join(','.join(j['rows'][start:min(n,start+12)]) for start in range(0,n,12))),('FACTORS',','.join(map(str,j['factors']))),('DIVISORS',','.join(map(str,j['divisors']))),('ROOT113',str(j['roots']['113'])),('ROOT191',str(j['roots']['191'])),('ROWCOUNT',str(n)),('LAST',prev),('WINDOWS','\n    '.join(windows))]:
    t=t.replace(k,v)
if n<len(j['rows']):
    s=templates[templates.index('theorem main :'):]
    s=s[:s.index('    change has 42 127')]
    s=s.replace(s.splitlines()[0],'theorem finiteForestPilot : True := by',1)
    s=s+t[:t.index('    have h3 :')]+f'    have exampleRow := allRows {n-1} (by decide)\n    trivial\n'
    imports='import Mathlib.Data.Nat.Prime.Basic\nimport Mathlib.Data.Finset.Card\nimport Mathlib.Data.Finset.Prod\nimport Mathlib.Data.Fintype.Fin\nopen Finset\nset_option maxRecDepth 131072\nset_option maxHeartbeats 100000000\n'
    output.write_text(imports+s)
    sys.exit(0)
s=templates[:templates.rindex('/--',0,templates.index('def H3 : Prop :='))]+templates[templates.index('\nsection\n'):]
s=s.replace('H1 → H2 → H3 → H4 → OMA.','H1 → H2 → OMA.').replace('      has 42 113 0 8589934592 {43,47,61,103,113} →\n      has 42 191 0 274877906944 {19,43,47,61,103,191} →\n','')
s=s.replace('    intro h1 h2 h3 h4\n','    intro h1 h2\n'+t)
s=s.replace('Four original frontier states suffice for the prime-103 child.','The two remaining positive-three states suffice for the prime-103 child.').replace('The 218 local states below use explicit proper factors','The original 218 local states and the 2,540 zero-three states use explicit proper factors')
buf=s.encode();assert len(buf)<=524288 and s.count('def H')==2 and not re.search(r'\b(?:sorry|admit|native_decide)\b',s)
output.write_bytes(buf)
print(json.dumps({'bytes':len(buf),'blob':hashlib.sha1(b'blob '+str(len(buf)).encode()+b'\0'+buf).hexdigest(),'sha256':hashlib.sha256(buf).hexdigest(),'extra_states':n,'checks':len(windows),'root_indices':j['roots']}))
